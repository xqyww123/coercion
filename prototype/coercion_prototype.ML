(*  Title:      contrib/coercion/prototype/coercion_prototype.ML

User-space prototype of the coercion inference of ai-artifacts/COERCION_PLAN.md (stage 0a: the
engine without deferred nodes), for stock Isabelle2026.  It has two solvers.  The reference version
computes every round of choice steps from the definitions by a sweep of the constraints.  The
incremental version (7.5, 7.6 "how these rounds are computed") runs the forced steps by a worklist
with a maintained topological order, and serves the rounds from data it maintains.

Stage 0b: deferred nodes (section 11).  The registry of node kinds (structure Node_Kinds; in the
patch it is part of Type_Infer_Context), the inference that handles nodes (11.3) as a check at
stage -1, and the nodes inside both solvers (11.4 to 11.6).
*)

signature NODE_KINDS =
sig
  datatype decision =
    Decide of term
  | Refine of typ
  | Wait
  type node = {head: term, typ: typ, args: unit -> term list, inst: typ -> typ}
  datatype reason = Undecided | Legacy
  type node_kind =
   {active: Proof.context -> bool,
    recognize: Proof.context -> term -> bool,
    examine: Proof.context -> {rigid: indexname -> bool} -> node -> decision,
    examine_final: Proof.context -> {rigid: indexname -> bool, batch: unit -> term list} ->
      node list -> decision list,
    report: Proof.context -> reason -> node list -> unit}
  val add_node_kind: string -> node_kind -> Context.generic -> Context.generic
  val active_kinds: Proof.context -> (string * node_kind) list
end;

structure Node_Kinds: NODE_KINDS =
struct

datatype decision =
  Decide of term
| Refine of typ
| Wait;

type node = {head: term, typ: typ, args: unit -> term list, inst: typ -> typ};

datatype reason = Undecided | Legacy;

type node_kind =
 {active: Proof.context -> bool,
  recognize: Proof.context -> term -> bool,
  examine: Proof.context -> {rigid: indexname -> bool} -> node -> decision,
  examine_final: Proof.context -> {rigid: indexname -> bool, batch: unit -> term list} ->
    node list -> decision list,
  report: Proof.context -> reason -> node list -> unit};

structure Kinds = Generic_Data
(
  type T = node_kind Symtab.table;
  val empty = Symtab.empty;
  val merge = Symtab.merge (K true);
);

fun add_node_kind name kind = Kinds.map (Symtab.update (name, kind));

(*by name*)
fun active_kinds ctxt =
  Symtab.fold_rev (fn (name, kind) => #active kind ctxt ? cons (name, kind))
    (Kinds.get (Context.Proof ctxt)) [];

end;


signature COERCION_PROTOTYPE =
sig
  datatype variance = COVARIANT | CONTRAVARIANT | INVARIANT | INVARIANT_TO of typ
  datatype coerce_arg = PERMIT | FORBID | LEAVE
  val enabled: bool Config.T
  val trace: bool Config.T
  val solver: string Config.T
  val small: int Config.T
  val sweeps: int Config.T
  val sweeps0: int Config.T
  val takeover: int Config.T
  val check_mode: string Config.T
  val add_coercion: term -> Context.generic -> Context.generic
  val add_type_map: term -> Context.generic -> Context.generic
  val add_coerce_args: string * coerce_arg list -> Context.generic -> Context.generic
  exception CLASH of int * (unit -> string)
  val infer_clash: Proof.context -> term list -> term list  (*exception CLASH*)
  val infer: Proof.context -> term list -> term list
  val infer_counts: Proof.context -> term list -> (string * int) list
  val infer_operation_counts: Proof.context -> term list -> (string * int) list
  val explicit: Proof.context -> (int list * term) list -> term list -> term list option
  val plain_reading: Proof.context -> (int list * term) list -> term list -> term list option
  val audit_reading: (Proof.context -> term list -> term list) -> Proof.context -> term list ->
   {reading: term list Exn.result, inference: string, decisions: (int list * term) list,
    failed: int list list, relative: (unit -> term list) option}
  val check: term list -> Proof.context -> (term list * Proof.context) option
  val check_nodes: term list -> Proof.context -> (term list * Proof.context) option
end;

structure Coercion_Prototype: COERCION_PROTOTYPE =
struct

(*** Coercion data: a mirror of what structure Subtyping keeps and does not export ***)

datatype variance = COVARIANT | CONTRAVARIANT | INVARIANT | INVARIANT_TO of typ;
datatype coerce_arg = PERMIT | FORBID | LEAVE;

type data =
 {coes: (term * (typ list * typ list)) Symreltab.table,  (*the declared coercions*)
  graph: int Graph.T,  (*over type constructor names, transitively closed; node: its arity*)
  tmaps: (term * variance list) Symtab.table,
  coerce_args: coerce_arg list Symtab.table};

(*what an inference reads of the data besides their tables*)
type derived =
 {closed: int Graph.T,  (*the transitive closure of the graph*)
  above: string list Symtab.table,  (*a head, then the heads above it, those with fewer heads
    below them first: an order that extends the order of the heads*)
  below: string list Symtab.table,  (*a head, then the heads below it, those with fewer heads
    above them first*)
  first_step: string * string -> string,  (*of an edge of closed: the second head of its first
    irreducible path; computed when first asked for, once for these data*)
  fun_edges: bool,  (*some coercion leads into "fun"*)
  depth: int};  (*the heads and one more, times the depth of the deepest type of a coercion*)

fun typ_depth (Type (_, Ts)) = 1 + fold (Integer.max o typ_depth) Ts 0
  | typ_depth _ = 0;

fun derive ({coes, graph, ...}: data) : derived =
  let
    (*a theory merge takes the union of two closed graphs, which need not be closed*)
    val closed =
      fold (fn ((a, _), bs) => fold (fn b => Graph.add_edge_trans_acyclic (a, b)) bs)
        (Graph.dest graph) graph;
    val coercion_depth =
      Symreltab.fold (fn (_, (co, _)) => Integer.max (typ_depth (fastype_of co))) coes 0;
    fun number side a = Graph.Keys.fold (K (Integer.add 1)) (side closed a) 0;
    (*a and the heads on one side of it, by their number of heads on the other side*)
    fun ordered side other =
      Symtab.make (Graph.keys closed |> map (fn a =>
        (a, a :: map #2 (sort (int_ord o apply2 #1)
          (map (fn h => (number other h, h)) (Graph.Keys.dest (side closed a)))))));
  in
    {closed = closed,
     above = ordered Graph.imm_succs Graph.imm_preds,
     below = ordered Graph.imm_preds Graph.imm_succs,
     first_step =
       Cache.create Symreltab.empty Symreltab.lookup Symreltab.update
         (fn edge => nth (hd (Graph.irreducible_paths closed edge)) 1),
     fun_edges = not (Graph.is_minimal closed "fun") handle Graph.UNDEF _ => false,
     depth = (length (Graph.keys graph) + 1) * coercion_depth}
  end;

(*the data, and what is derived from them: computed at most once for each value of the data*)
fun with_derived (data: data) = (data, Lazy.lazy (fn () => derive data));

structure Data = Generic_Data
(
  type T = data * derived lazy;
  val empty: T =
    with_derived
      {coes = Symreltab.empty, graph = Graph.empty, tmaps = Symtab.empty,
       coerce_args = Symtab.empty};
  fun merge
     (({coes = coes1, graph = graph1, tmaps = tmaps1, coerce_args = coerce_args1}, _),
      ({coes = coes2, graph = graph2, tmaps = tmaps2, coerce_args = coerce_args2}, _)) : T =
    with_derived
      {coes = Symreltab.merge (K true) (coes1, coes2),
       graph = Graph.merge (op =) (graph1, graph2),
       tmaps = Symtab.merge (K true) (tmaps1, tmaps2),
       coerce_args = Symtab.merge (K true) (coerce_args1, coerce_args2)};
);

fun map_data f = Data.map (with_derived o f o #1);

(*no composite is derived for the new edges of the closure, unlike Subtyping.add_coercion: F3 walks
  a path one declared coercion at a time*)
fun add_coercion raw_t context =
  let
    val ctxt = Context.proof_of context;
    val t = singleton (Variable.polymorphic ctxt) raw_t;
    fun err () =
      error ("Bad type for a coercion:\n" ^ Syntax.string_of_term ctxt t ^ " :: " ^
        Syntax.string_of_typ ctxt (fastype_of t));
    val (T1, T2) = Term.dest_funT (fastype_of t) handle TYPE _ => err ();
    val (a, Ts) = dest_Type T1 handle TYPE _ => err ();
    val (b, Us) = dest_Type T2 handle TYPE _ => err ();
    fun update ({coes, graph, tmaps, coerce_args}: data) : data =
      let
        val G' =
          fold (fn node => perhaps (try (Graph.new_node node)))
            [(a, length Ts), (b, length Us)] graph;
        val G'' = Graph.add_edge_trans_acyclic (a, b) G'
          handle Graph.CYCLES _ =>
            error (Syntax.string_of_typ ctxt T2 ^ " is already a subtype of " ^
              Syntax.string_of_typ ctxt T1);
      in
        {coes = Symreltab.update ((a, b), (t, (Ts, Us))) coes, graph = G'', tmaps = tmaps,
         coerce_args = coerce_args}
      end;
  in map_data update context end;

(*as Subtyping.add_type_map*)
fun add_type_map raw_t context =
  let
    val ctxt = Context.proof_of context;
    val t = singleton (Variable.polymorphic ctxt) raw_t;
    fun bad () =
      error ("Not a proper map function: " ^ Syntax.string_of_term ctxt t ^ " :: " ^
        Syntax.string_of_typ ctxt (fastype_of t));
    val is_funtype = fn Type ("fun", [_, _]) => true | _ => false;
    val ((fis, T1), T2) = apfst split_last (strip_type (fastype_of t))
      handle List.Empty => bad ();
    fun gen_arg_var ([], []) = []
      | gen_arg_var (Ts, (U, U') :: Us) =
          if U = U' then
            if null (Term.add_tvarsT U []) then INVARIANT_TO U :: gen_arg_var (Ts, Us)
            else if Term.is_TVar U then INVARIANT :: gen_arg_var (Ts, Us)
            else bad ()
          else
            (case Ts of
              [] => bad ()
            | (T, T') :: Ts =>
                if T = U andalso T' = U' then COVARIANT :: gen_arg_var (Ts, Us)
                else if T = U' andalso T' = U then CONTRAVARIANT :: gen_arg_var (Ts, Us)
                else bad ())
      | gen_arg_var _ = bad ();
    fun check_map_fun fis (Type (C1, Ts)) (Type (C2, Us)) _ =
          if C1 = C2 andalso not (null fis) andalso forall is_funtype fis
          then ((map dest_funT fis, Ts ~~ Us), C1)
          else bad ()
      | check_map_fun fis T1 T2 true =
          let val (fis', T') = split_last fis
          in check_map_fun fis' T' (T1 --> T2) false end
      | check_map_fun _ _ _ _ = bad ();
    val (res, C) = check_map_fun fis T1 T2 true;
    val variances = gen_arg_var res;
  in
    map_data (fn {coes, graph, tmaps, coerce_args} =>
      {coes = coes, graph = graph, tmaps = Symtab.update (C, (t, variances)) tmaps,
       coerce_args = coerce_args}) context
  end;

fun add_coerce_args spec =
  map_data (fn {coes, graph, tmaps, coerce_args} =>
    {coes = coes, graph = graph, tmaps = tmaps, coerce_args = Symtab.update spec coerce_args});

val parse_coerce_arg =
  Args.$$$ "+" >> K PERMIT || Args.$$$ "-" >> K FORBID || Args.$$$ "0" >> K LEAVE;

val _ =
  Theory.setup
   (Attrib.setup \<^binding>\<open>xcoercion\<close>
      (Args.term >> (fn t => Thm.declaration_attribute (K (add_coercion t))))
      "prototype: declaration of a coercion" #>
    Attrib.setup \<^binding>\<open>xcoercion_map\<close>
      (Args.term >> (fn t => Thm.declaration_attribute (K (add_type_map t))))
      "prototype: declaration of a map function" #>
    Attrib.setup \<^binding>\<open>xcoercion_args\<close>
      (Args.const {proper = false, strict = false} -- Scan.lift (Scan.repeat1 parse_coerce_arg) >>
        (fn spec => Thm.declaration_attribute (K (add_coerce_args spec))))
      "prototype: declaration of constants with coercion-invariant arguments");

val enabled = Attrib.setup_config_bool \<^binding>\<open>coercion_prototype\<close> (K false);
val trace = Attrib.setup_config_bool \<^binding>\<open>coercion_prototype_trace\<close> (K false);

(*"reference", "fast" (the incremental version) or "auto"*)
val solver = Attrib.setup_config_string \<^binding>\<open>coercion_prototype_solver\<close> (K "reference");
(*auto: a batch of at most small generated constraints is solved by sweeps, as long as they read
  at most sweeps times the generated constraints plus sweeps0*)
val small = Attrib.setup_config_int \<^binding>\<open>coercion_prototype_small\<close> (K 256);
val sweeps = Attrib.setup_config_int \<^binding>\<open>coercion_prototype_sweeps\<close> (K 10);
val sweeps0 = Attrib.setup_config_int \<^binding>\<open>coercion_prototype_sweeps0\<close> (K 256);
(*for the tests: "auto" hands over at the fixpoint of the sweeps with this number (never: ~1)*)
val takeover = Attrib.setup_config_int \<^binding>\<open>coercion_prototype_takeover\<close> (K ~1);

(*for tests (T14) of the incremental version: "none"; "against_sweep": it checks its forced steps
  and maintained data against a sweep at every fixpoint; "rounds_by_sweep": it computes every round
  by the sweep of the reference version*)
val check_mode =
  Attrib.setup_config_string \<^binding>\<open>coercion_prototype_check\<close> (K "none");



(*** The inference ***)

(** basics **)

(*an error of the inference: its kind (the n of "En" in the plan) and its text*)
exception CLASH of int * (unit -> string);
fun clash code msg = raise CLASH (code, msg);

fun norm_typ tye T =
  (case Type_Infer.deref tye T of
    Type (a, Ts) => Type (a, map (norm_typ tye) Ts)
  | U => U);

(*the head of a type that is not a parameter, under the substitution*)
fun head_of tye T =
  (case Type_Infer.deref tye T of
    Type (a, _) => a
  | _ => raise Fail "head_of");

structure Pgraph = Graph(type key = indexname val ord = Term_Ord.fast_indexname_ord);
structure Origtab =
  Table(type key = int * int list val ord = prod_ord int_ord (list_ord int_ord));
(*the number of a deferred node (11.2, 11.4): its walk order in the batch, or the number of the node
  in whose decided term it was found followed by its walk order there; compared lexicographically*)
structure Nodetab = Table(type key = int list val ord = dict_ord int_ord);


(* unification with sorts: a copy of Type_Infer_Context.unify, which is not exported *)

(*the text of the failure is made only when it is shown: making it prints types*)
exception NO_UNIFIER of unit -> string;

(*assign_first (xi, yi): of two parameters, xi is the one assigned (stock: always)*)
fun strong_unify_by ctxt assign_first =
  let
    val thy = Proof_Context.theory_of ctxt;
    fun mg_domain a S =
      Sorts.mg_domain (Sign.classes_of thy) a S
        handle Sorts.CLASS_ERROR e =>
          raise NO_UNIFIER (fn () => Sorts.class_error (Context.Proof ctxt) e);

    fun not_of_sort x S' S () =
      "Variable " ^ x ^ "::" ^ Syntax.string_of_sort ctxt S' ^ " not of sort " ^
        Syntax.string_of_sort ctxt S;

    fun meet (_, []) tye_idx = tye_idx
      | meet (Type (a, Ts), S) tye_idx = meets (Ts, mg_domain a S) tye_idx
      | meet (TFree (x, S'), S) tye_idx =
          if Sign.subsort thy (S', S) then tye_idx
          else raise NO_UNIFIER (not_of_sort x S' S)
      | meet (TVar (xi, S'), S) (tye_idx as (tye, idx)) =
          if Sign.subsort thy (S', S) then tye_idx
          else if Type_Infer.is_param xi then
            (Vartab.update_new
              (xi, Type_Infer.mk_param idx (Sign.inter_sort thy (S', S))) tye, idx + 1)
          else raise NO_UNIFIER (not_of_sort (Term.string_of_vname xi) S' S)
    and meets (T :: Ts, S :: Ss) (tye_idx as (tye, _)) =
          meets (Ts, Ss) (meet (Type_Infer.deref tye T, S) tye_idx)
      | meets _ tye_idx = tye_idx;

    fun occurs_check tye xi (TVar (xi', _)) =
          if xi = xi' then raise NO_UNIFIER (K "Occurs check!")
          else
            (case Vartab.lookup tye xi' of
              NONE => ()
            | SOME T => occurs_check tye xi T)
      | occurs_check tye xi (Type (_, Ts)) = List.app (occurs_check tye xi) Ts
      | occurs_check _ _ _ = ();

    fun assign xi (T as TVar (xi', _)) S env =
          if xi = xi' then env
          else env |> meet (T, S) |>> Vartab.update_new (xi, T)
      | assign xi T S (env as (tye, _)) =
          (occurs_check tye xi T; env |> meet (T, S) |>> Vartab.update_new (xi, T));

    fun show_tycon (a, Ts) =
      quote (Syntax.string_of_typ ctxt (Type (a, replicate (length Ts) dummyT)));

    fun unif (T1, T2) (env as (tye, _)) =
      (case apply2 (`Type_Infer.is_paramT o Type_Infer.deref tye) (T1, T2) of
        ((true, X as TVar (xi, S)), (true, Y as TVar (yi, S'))) =>
          if assign_first (xi, yi) then assign xi Y S env else assign yi X S' env
      | ((true, TVar (xi, S)), (_, T)) => assign xi T S env
      | ((_, T), (true, TVar (xi, S))) => assign xi T S env
      | ((_, Type (a, Ts)), (_, Type (b, Us))) =>
          if a <> b then
            raise NO_UNIFIER (fn () =>
              "Clash of types " ^ show_tycon (a, Ts) ^ " and " ^ show_tycon (b, Us))
          else fold unif (Ts ~~ Us) env
      | ((_, T), (_, U)) => if T = U then env else raise NO_UNIFIER (K ""));
  in unif end;

fun strong_unify ctxt = strong_unify_by ctxt (K true);


(* plain type inference on a prepared batch, without a message at a clash:
   a copy of the walk of Type_Infer_Context.infer *)

exception PLAIN_FAILED;

fun plain_infer ctxt ts idx =
  let
    fun inf _ (Const (_, T)) tye_idx = (T, tye_idx)
      | inf _ (Free (_, T)) tye_idx = (T, tye_idx)
      | inf _ (Var (_, T)) tye_idx = (T, tye_idx)
      | inf bs (Bound i) tye_idx =
          (nth bs i handle General.Subscript =>
            error ("Loose bound variable: B." ^ string_of_int i), tye_idx)
      | inf bs (Abs (_, T, t)) tye_idx =
          let val (U, tye_idx') = inf (T :: bs) t tye_idx
          in (T --> U, tye_idx') end
      | inf bs (t $ u) tye_idx =
          let
            val (T, tye_idx') = inf bs t tye_idx;
            val (U, (tye, idx)) = inf bs u tye_idx';
            val V = Type_Infer.mk_param idx [];
            val tye_idx'' = strong_unify ctxt (U --> V, T) (tye, idx + 1)
              handle NO_UNIFIER _ => raise PLAIN_FAILED;
          in (V, tye_idx'') end;
  in fold (snd oo inf []) ts (Vartab.empty, idx) end;


(* the fixed surroundings of one inference *)

(*operation counts of one inference: for the trace and infer_counts; the others for T14 (a)*)
type counts =
 {rounds: int Unsynchronized.ref,
  trials: int Unsynchronized.ref,  (*fit trials: single ones and combined assignments*)
  region_visits: int Unsynchronized.ref,  (*parameters that condition 3 visits*)
  written_trials: int Unsynchronized.ref,  (*trial constraints of step 2b*)
  steps: int Unsynchronized.ref,  (*a constraint taken from the worklist*)
  index_updates: int Unsynchronized.ref,  (*an entry of the occurrence index added or removed*)
  looks: int Unsynchronized.ref,  (*a constraint or obligation the worklist rule of 7.5 looks at*)
  trial_steps: int Unsynchronized.ref,  (*of these, inside a trial*)
  updates: int Unsynchronized.ref,  (*a counter, flag, property or mark changed*)
  heads: int Unsynchronized.ref,  (*a head looked at: in a head set, as a candidate*)
  cycle_steps: int Unsynchronized.ref,  (*a parameter or constraint the search of the order visits*)
  against_order: int Unsynchronized.ref,  (*a constraint that enters against the order*)
  order_updates: int Unsynchronized.ref,  (*a label of the order written*)
  merge_entries: int Unsynchronized.ref,  (*a constraint a merge puts back into the order*)
  touched: int Unsynchronized.ref,  (*a constraint or obligation touched by applying a log*)
  waiting_steps: int Unsynchronized.ref,  (*a parameter or constraint a sweep of a part visits, or
    an obligation read to find a waiting root*)
  obligation_steps: int Unsynchronized.ref,  (*an obligation F7 is tried on*)
  type_nodes: int Unsynchronized.ref,  (*a node of a type read with the substitution*)
  sweep_reads: int Unsynchronized.ref,  (*a constraint a sweep of G reads, a parameter a walk of
    G reaches*)
  pass_reads: int Unsynchronized.ref,  (*a constraint a pass of the reference's forced steps reads*)
  budget: int Unsynchronized.ref,  (*the reads the reference solver may make before the incremental
    one takes over; negative: no bound*)
  examinations: int Unsynchronized.ref,  (*a call of examine*)
  node_looks: int Unsynchronized.ref,  (*a deferred node looked at: whether a fixpoint examines it,
    whether it is undecided, on the way to the node a decision marks*)
  final_rounds: int Unsynchronized.ref,
  copies: int Unsynchronized.ref,  (*a copy solved for a final round*)
  in_trial: int Unsynchronized.ref,  (*the depth of trials*)
  smaller_head_set: string option Unsynchronized.ref};  (*T14 (b): first maintained head set
    smaller than the swept one*)

fun count (r: int Unsynchronized.ref) n = r := ! r + n;

(*f () computed at most once: for a value that one thread uses*)
fun once f =
  let val result = Unsynchronized.ref NONE in
    fn () =>
      (case ! result of
        SOME y => y
      | NONE => let val y = f () in result := SOME y; y end)
  end;

(*the sweeps have read more than their bound*)
exception OVER_BUDGET;

fun count_reads ({sweep_reads, pass_reads, budget, ...}: counts) sel n =
  (count (sel (sweep_reads, pass_reads)) n;
   if ! budget >= 0 andalso ! sweep_reads + ! pass_reads > ! budget then raise OVER_BUDGET else ());

(*the counts of the work as they are now, to be put back: what is done again from this point is
  counted once; the reads stay*)
fun saved_counts (counts: counts) =
  let
    val {rounds, trials, region_visits, written_trials, steps, index_updates, looks, trial_steps,
      updates, heads, cycle_steps, against_order, order_updates, merge_entries, touched,
      waiting_steps, obligation_steps, type_nodes, examinations, node_looks, final_rounds, copies,
      ...} = counts;
    val refs =
      [rounds, trials, region_visits, written_trials, steps, index_updates, looks, trial_steps,
       updates, heads, cycle_steps, against_order, order_updates, merge_entries, touched,
       waiting_steps, obligation_steps, type_nodes, examinations, node_looks, final_rounds, copies];
    val values = map ! refs;
  in fn () => ListPair.app (op :=) (refs, values) end;

fun new_counts () : counts =
 {rounds = Unsynchronized.ref 0, trials = Unsynchronized.ref 0,
  region_visits = Unsynchronized.ref 0, written_trials = Unsynchronized.ref 0,
  steps = Unsynchronized.ref 0, index_updates = Unsynchronized.ref 0,
  looks = Unsynchronized.ref 0, trial_steps = Unsynchronized.ref 0,
  updates = Unsynchronized.ref 0, heads = Unsynchronized.ref 0,
  cycle_steps = Unsynchronized.ref 0, against_order = Unsynchronized.ref 0,
  order_updates = Unsynchronized.ref 0, merge_entries = Unsynchronized.ref 0,
  touched = Unsynchronized.ref 0, waiting_steps = Unsynchronized.ref 0,
  obligation_steps = Unsynchronized.ref 0, type_nodes = Unsynchronized.ref 0,
  sweep_reads = Unsynchronized.ref 0, pass_reads = Unsynchronized.ref 0,
  budget = Unsynchronized.ref ~1, examinations = Unsynchronized.ref 0,
  node_looks = Unsynchronized.ref 0, final_rounds = Unsynchronized.ref 0,
  copies = Unsynchronized.ref 0,
  in_trial = Unsynchronized.ref 0, smaller_head_set = Unsynchronized.ref NONE};

(*an answer of examine_final, with what it read (11.5): the arguments of the nodes at the
  positions used, and the answers of inst to the types each node asked, finished with the nodes'
  types and heads into key; the batch, if it read it, as kind_batch gave it (already finished)*)
type memo_entry =
 {kind: string, size: int, used: int list, asked: typ list list, key: typ list * term list,
  batch: term list option, answers: Node_Kinds.decision list};

type env =
 {ctxt: Proof.context,
  data: data,
  closed: int Graph.T,  (*the transitive closure of the graph of the data*)
  above: string list Symtab.table,  (*of the derived data, as are below and first_step*)
  below: string list Symtab.table,
  first_step: string * string -> string,
  fun_edges: bool,  (*some coercion leads into "fun"*)
  limit: unit -> int,  (*on the parameters the solver may create; computed when first asked for*)
  solver: string,
  check: string,
  kinds: (string * Node_Kinds.node_kind) list,  (*the active node kinds when the batch has a node
    (none: no head is looked up)*)
  memo: memo_entry list Unsynchronized.ref,  (*of one check, with its attempt (11.5)*)
  counts: counts};

(*the same surroundings with counts of their own: what a check computes is not counted*)
fun uncounted
    ({ctxt, data, closed, above, below, first_step, fun_edges, limit, solver, check,
      kinds, memo, ...}: env) : env =
  {ctxt = ctxt, data = data, closed = closed, above = above, below = below,
   first_step = first_step, fun_edges = fun_edges,
   limit = limit, solver = solver, check = check, kinds = kinds,
   memo = memo, counts = new_counts ()};

(*the parameters of types, with the substitution applied*)
fun params_of (env: env) tye Ts =
  let val Us = map (norm_typ tye) Ts in
    count (#type_nodes (#counts env)) (fold (Integer.add o Term.size_of_typ) Us 0);
    filter (Type_Infer.is_param o #1) (fold Term.add_tvarsT Us [])
  end;

(*f inside a trial*)
fun in_trial (env: env) f x =
  let
    val depth = #in_trial (#counts env);
    val _ = count depth 1;
    val result = Exn.result f x;
    val _ = count depth ~1;
  in Exn.release result end;

fun le_head ({closed, ...}: env) (a, b) = a = b orelse Graph.is_edge closed (a, b);
(*a head and the heads above it (below it), in an order that extends the order of the heads
  upwards (downwards)*)
fun heads_above ({above, ...}: env) a = the_default [a] (Symtab.lookup above a);
fun heads_below ({below, ...}: env) a = the_default [a] (Symtab.lookup below a);

(*the step F3 takes from head a towards head b, with the head it leads to: the coercion declared
  for the pair, else the first one on the first irreducible path, which is a declared one*)
fun coercion_step ({data, closed, first_step, ...}: env) (a, b) =
  (case Symreltab.lookup (#coes data) (a, b) of
    SOME entry => SOME (entry, b)
  | NONE =>
      if Graph.is_edge closed (a, b) then
        let val p = first_step (a, b)
        in SOME (the (Symreltab.lookup (#coes data) (a, p)), p) end
      else NONE);
fun edge_into ({closed, ...}: env) a =
  not (Graph.is_minimal closed a) handle Graph.UNDEF _ => false;
fun edge_out_of ({closed, ...}: env) a =
  not (Graph.is_maximal closed a) handle Graph.UNDEF _ => false;

(*without the text that Proof_Context.arity_sorts makes for a missing arity*)
fun admits ({ctxt, ...}: env) h S =
  null S orelse
    (Sorts.mg_domain (Sign.classes_of (Proof_Context.theory_of ctxt)) h S; true)
      handle Sorts.CLASS_ERROR _ => false;

fun typ_string ({ctxt, ...}: env) tye T =
  let
    val show = Term.map_atyps (fn U => if Type_Infer.is_paramT U then dummyT else U);
  in quote (Syntax.string_of_typ ctxt (show (norm_typ tye T))) end;


(* the solver state *)

type cstr = {lhs: typ, rhs: typ, origin: int * int list};
type obligation = {opT: typ, dom: typ, ran: typ, marker: int};

(*a deferred node (section 11) as the walk over the text records it; in the working batch, the
  application is a reference to it (node_ref)*)
type node_entry =
 {kind: string,
  head: term,  (*as the kind recognized it: without the constraints around it*)
  spine: term,  (*the application as generated*)
  args: term list,  (*as generated, without the insertion points of the node's own operands*)
  argTs: typ list,
  headT: typ,  (*T*)
  doms: typ list,  (*the types its operands are expected at*)
  result: typ,
  binders: typ list,  (*the types of the binders in scope, innermost first*)
  parent: int list option,  (*the nearest node that contains it in its arguments*)
  coerce: bool};  (*coercions are permitted where it stands*)

fun map_node_entry f g
    ({kind, head, spine, args, argTs, headT, doms, result, binders, parent, coerce}: node_entry) =
  let val (spine', args') = f (spine, args) in
   {kind = kind, head = head, spine = spine', args = args', argTs = argTs, headT = headT,
    doms = doms, result = result, binders = binders, parent = g parent, coerce = coerce}
  end;

(*what an examination read (11.4): the node's type, and each type asked through inst with its
  answer*)
type stamp = typ * (typ * typ) list;

(*Open (the stamp of its last examination, marked); Done (the term the kind decided, the application
  generated for it: its arguments are placeholders, see arg_placeholder)*)
datatype node_status = Open of stamp option * bool | Done of term * term;

(*by number*)
type nodes = (node_entry * node_status) Nodetab.table;

(*the nearest undecided node that contains node i in its arguments, past decided ones (11.4).  The
  path is compressed: node i and the decided nodes passed point to the last decided node passed, so
  that only the direct children of an undecided node point to it.  looked: given the number of nodes
  looked at*)
fun open_parent looked i (nodes: nodes) =
  let
    fun up passed (p as SOME j) =
          (case Nodetab.lookup nodes j of
            SOME ({parent, ...}, Done _) => up (j :: passed) parent
          | _ => (p, passed))  (*NONE: the arguments of j are still being walked (11.3)*)
      | up passed NONE = (NONE, passed);
    val (p, passed) = up [i] (#parent (#1 (the (Nodetab.lookup nodes i))));
    val _ = looked (length passed);
    val point = apfst (map_node_entry I (K (SOME (hd passed))));
  in (p, fold (fn k => Nodetab.map_entry k point) (tl passed) nodes) end;

(*the node that the decision of node i marks, if any, and the nodes with it marked*)
fun mark_parent looked i nodes =
  (case open_parent looked i nodes of
    (SOME j, nodes') =>
      (case Nodetab.lookup nodes' j of
        SOME (entry, Open (stamp, _)) =>
          (SOME j, Nodetab.update (j, (entry, Open (stamp, true))) nodes')
      | _ => (NONE, nodes'))
  | (NONE, nodes') => (NONE, nodes'));

(*the undecided nodes removed: the copy of a final round (11.5)*)
fun drop_open (nodes: nodes) =
  Nodetab.fold (fn (i, (_, Open _)) => Nodetab.delete i | _ => I) nodes nodes;

(*the undecided nodes, by number*)
fun open_nodes (nodes: nodes) = Nodetab.fold_rev (fn (i, (_, Open _)) => cons i | _ => I) nodes [];

(*the terms the decided nodes were decided to, by number*)
fun decisions (nodes: nodes) =
  Nodetab.fold_rev (fn (i, (_, Done (t, _))) => cons (i, t) | _ => I) nodes [];

(*the tables of the preparation (draft 4.7): a written parameter, the parameter that stands for it;
  a free or schematic variable, its parameter*)
type tables = {params: typ Vartab.table, vars: typ Vartab.table};

(*a schematic variable that heads deferred nodes: its nodes, and its decision once it has one
  (11.4)*)
type var_heads = (int list list * term option) Vartab.table;

(*a written parameter (11.2) read through the table of the preparation; one that is not in it is
  entered with a new parameter (draft 4.2 rule 2)*)
fun written_param (xi, S) (st as ({params, vars}: tables, idx)) =
  (case Vartab.lookup params xi of
    SOME U => (U, st)
  | NONE =>
      let val U = Type_Infer.mk_param idx S
      in (U, ({params = Vartab.update (xi, U) params, vars = vars}, idx + 1)) end);

(*a type written with written parameters, its parameters read through the table*)
fun read_written (Type (a, Ts)) st =
      let val (Us, st') = fold_map read_written Ts st in (Type (a, Us), st') end
  | read_written (T as TVar (xi, S)) st =
      if Type_Infer.is_param xi then written_param (xi, S) st else (T, st)
  | read_written T st = (T, st);

type state =
 {tye: typ Vartab.table,
  idx: int,
  cs: cstr list,  (*the remaining subtype constraints lhs <: rhs*)
  obls: obligation list,  (*the waiting operator obligations*)
  recs: (term * typ * typ) Origtab.table,  (*the coercion F3 took at an origin, with its two types*)
  markers: int,
  created: int,
  nodes: nodes,
  var_heads: var_heads,
  tables: tables,
  var_types: typ list};  (*the types of the free and schematic variables and the type slots, of the
    batch and of the decided terms (section 0)*)

fun map_tye_idx f
    ({tye, idx, cs, obls, recs, markers, created, nodes, var_heads, tables, var_types}: state) =
  let val (tye', idx') = f (tye, idx)
  in {tye = tye', idx = idx', cs = cs, obls = obls, recs = recs, markers = markers,
    created = created, nodes = nodes, var_heads = var_heads, tables = tables,
    var_types = var_types}: state end;

fun map_cs f
    ({tye, idx, cs, obls, recs, markers, created, nodes, var_heads, tables, var_types}: state) =
  {tye = tye, idx = idx, cs = f cs, obls = obls, recs = recs, markers = markers,
   created = created, nodes = nodes, var_heads = var_heads, tables = tables,
   var_types = var_types}: state;

fun map_obls f
    ({tye, idx, cs, obls, recs, markers, created, nodes, var_heads, tables, var_types}: state) =
  {tye = tye, idx = idx, cs = cs, obls = f obls, recs = recs, markers = markers,
   created = created, nodes = nodes, var_heads = var_heads, tables = tables,
   var_types = var_types}: state;

fun map_recs f
    ({tye, idx, cs, obls, recs, markers, created, nodes, var_heads, tables, var_types}: state) =
  {tye = tye, idx = idx, cs = cs, obls = obls, recs = f recs, markers = markers,
   created = created, nodes = nodes, var_heads = var_heads, tables = tables,
   var_types = var_types}: state;

fun map_markers f
    ({tye, idx, cs, obls, recs, markers, created, nodes, var_heads, tables, var_types}: state) =
  {tye = tye, idx = idx, cs = cs, obls = obls, recs = recs, markers = f markers,
   created = created, nodes = nodes, var_heads = var_heads, tables = tables,
   var_types = var_types}: state;

fun map_created f
    ({tye, idx, cs, obls, recs, markers, created, nodes, var_heads, tables, var_types}: state) =
  {tye = tye, idx = idx, cs = cs, obls = obls, recs = recs, markers = markers,
   created = f created, nodes = nodes, var_heads = var_heads, tables = tables,
   var_types = var_types}: state;

fun map_nodes f
    ({tye, idx, cs, obls, recs, markers, created, nodes, var_heads, tables, var_types}: state) =
  {tye = tye, idx = idx, cs = cs, obls = obls, recs = recs, markers = markers,
   created = created, nodes = f nodes, var_heads = var_heads, tables = tables,
   var_types = var_types}: state;

fun map_var_heads f
    ({tye, idx, cs, obls, recs, markers, created, nodes, var_heads, tables, var_types}: state) =
  {tye = tye, idx = idx, cs = cs, obls = obls, recs = recs, markers = markers,
   created = created, nodes = nodes, var_heads = f var_heads, tables = tables,
   var_types = var_types}: state;

fun map_tables_idx f
    ({tye, idx, cs, obls, recs, markers, created, nodes, var_heads, tables, var_types}: state) =
  let val (tables', idx') = f (tables, idx)
  in {tye = tye, idx = idx', cs = cs, obls = obls, recs = recs, markers = markers,
    created = created, nodes = nodes, var_heads = var_heads, tables = tables',
    var_types = var_types}: state end;

fun map_var_types f
    ({tye, idx, cs, obls, recs, markers, created, nodes, var_heads, tables, var_types}: state) =
  {tye = tye, idx = idx, cs = cs, obls = obls, recs = recs, markers = markers,
   created = created, nodes = nodes, var_heads = var_heads, tables = tables,
   var_types = f var_types}: state;

(*the variables' parameters (section 0)*)
fun var_params (env: env) ({tye, var_types, ...}: state) =
  Vartab.make_set (map #1 (params_of env tye var_types));

fun unify_eq_by (env: env) assign_first (T, U) (st: state) =
  map_tye_idx (strong_unify_by (#ctxt env) assign_first (T, U)) st
    handle NO_UNIFIER msg =>
      clash 0 (fn () =>
        (case msg () of
          "" =>
            "Clash of types " ^ typ_string env (#tye st) T ^ " and " ^
              typ_string env (#tye st) U
        | text => text));

fun unify_eq env = unify_eq_by env (K true);

(*a parameter of the walk over the text*)
fun fresh_walk S (st: state) =
  (Type_Infer.mk_param (#idx st) S, map_tye_idx (apsnd (Integer.add 1)) st);

(*a parameter the solver creates*)
fun fresh (env: env) S (st: state) =
  if #created st >= #limit env () then
    clash 6 (K "Coercion inference stopped: these constraints require types of unbounded depth")
  else fresh_walk S (map_created (Integer.add 1) st);


(* what an inference hands out for the audit of R1 (draft 4.5) *)

(*the inference that read the batch or ended in its error ("stage 0", "attempt" or "solver"), its
  node table, the decisions it applied or began to apply (the latest first: one whose node is not
  decided failed), and the solver's working batch and its state after each decision (the latest
  first)*)
type audit =
 {inference: string Unsynchronized.ref,
  nodes: (unit -> nodes) Unsynchronized.ref,
  tried: (int list * term) list Unsynchronized.ref,
  generated: term list Unsynchronized.ref,
  states: state list Unsynchronized.ref};

structure Audit_Data = Proof_Data(type T = audit option; fun init _ = NONE);

fun audited ctxt f = (case Audit_Data.get ctxt of SOME a => f a | NONE => ());

fun audit_start ctxt inference nodes generated =
  audited ctxt (fn {inference = name, nodes = nodes', tried, generated = generated', states} =>
    (name := inference; nodes' := nodes; tried := []; generated' := generated; states := []));

fun audit_tried ctxt decision =
  audited ctxt (fn a => Unsynchronized.change (#tried a) (cons decision));

fun audit_state ctxt (st: state) =
  audited ctxt (fn a => (Unsynchronized.change (#states a) (cons st); #nodes a := K (#nodes st)));

(*head h applied to fresh parameters, for a parameter of sort S*)
fun head_instance (env: env) h S st =
  let
    val Ss = Proof_Context.arity_sorts (#ctxt env) h S
      handle ERROR msg => clash 5 (K msg);
    val (Ts, st') = fold_map (fresh env) Ss st;
  in (Type (h, Ts), st') end;

fun assign_head env (TVar (xi, S)) h st =
      let val (T, st') = head_instance env h S st
      in map_tye_idx (apfst (Vartab.update_new (xi, T))) st' end
  | assign_head _ _ _ _ = raise Fail "assign_head";

(*the numbers, separated by "_", in a name that was made of the prefix and them*)
fun dest_numbers prefix x =
  if String.isPrefix prefix x then
    let val ns = space_explode "_" (String.extract (x, size prefix, NONE)) in
      if not (null ns) andalso
        forall (fn n => n <> "" andalso forall Symbol.is_ascii_digit (raw_explode n)) ns
      then SOME (map (the o Int.fromString) ns) else NONE
    end
  else NONE;

fun spell_numbers ns = space_implode "_" (map string_of_int ns);

fun dest_index prefix x = (case dest_numbers prefix x of SOME [n] => SOME n | _ => NONE);

val marker_prefix = "_coercion_point_";
fun marker_name i = marker_prefix ^ string_of_int i;
val dest_marker = dest_index marker_prefix;

(*an insertion point around u, whose type S stands where T is expected*)
fun insertion_point (S, T) u (st: state) =
  let val m = #markers st in
    (Free (marker_name m, S --> T) $ u,
      st |> map_cs (cons {lhs = S, rhs = T, origin = (m, [])}) |> map_markers (Integer.add 1))
  end;


(** forced steps (F1 to F7) **)

fun variances (env: env) a n =
  (case Symtab.lookup (#tmaps (#data env)) a of
    NONE => replicate n INVARIANT
  | SOME (_, vs) => vs);

(*F1 to F5 on a constraint, with an equation solved by unify: NONE when no step applies, else the
  constraints that replace it*)
fun forced_step (env: env) unify (c as {lhs, rhs, origin = (m, path)}: cstr) (st: state) =
  let
    fun no_coercion tye L R () =
      "no coercion from " ^ typ_string env tye L ^ " to " ^ typ_string env tye R;
    val tye = #tye st;
    val L = Type_Infer.deref tye lhs;
    val R = Type_Infer.deref tye rhs;
  in
    if L = R then SOME ([], st)
    else
      (case (L, R) of
        (Type (a, As), Type (b, Bs)) =>
          if a = b then
            let
              fun arg (i, (v, (A, B))) (cs, st) =
                (case v of
                  COVARIANT => ({lhs = A, rhs = B, origin = (m, i :: path)} :: cs, st)
                | CONTRAVARIANT => ({lhs = B, rhs = A, origin = (m, i :: path)} :: cs, st)
                | INVARIANT => (cs, unify (A, B) st)
                | INVARIANT_TO V => (cs, st |> unify (A, V) |> unify (B, V)));
            in SOME (fold_index arg (variances env a (length As) ~~ (As ~~ Bs)) ([], st)) end
          else
            (case coercion_step env (a, b) of
              NONE => clash 1 (no_coercion tye L R)
            | SOME ((co, (Ts, Us)), p) =>
                let
                  fun new () =
                    let
                      val (inst, st') =
                        fold_map (fn (xi, S) => fn st =>
                          let val (T, st') = fresh env S st in ((xi, T), st') end)
                          (Term.add_tvars co []) st;
                      val substT = Term.typ_subst_TVars inst;
                      val src = Type (a, map substT Ts);
                      val tgt = Type (p, map substT Us);
                    in
                      ((src, tgt),
                        map_recs (Origtab.update ((m, path), (Term.subst_TVars inst co, src, tgt)))
                          st')
                    end;
                  (*the instance recorded at the origin, in the audit's solve of E(C) relative to
                    the choices (draft 4.5)*)
                  val ((src, tgt), st'') =
                    (case Origtab.lookup (#recs st) (m, path) of
                      SOME (_, src as Type (a', _), tgt as Type (p', _)) =>
                        if a' = a andalso p' = p then ((src, tgt), st) else new ()
                    | _ => new ());
                in
                  SOME ([{lhs = L, rhs = src, origin = (m, ~1 :: path)},
                    {lhs = tgt, rhs = R, origin = (m, ~2 :: path)}], st'')
                end)
      | (TVar (xi, _), Type (b, _)) =>
          if not (Type_Infer.is_param xi) then SOME ([], unify (L, R) st)
          else if edge_into env b then NONE
          else SOME ([c], assign_head env L b st)
      | (Type (a, _), TVar (xi, _)) =>
          if not (Type_Infer.is_param xi) then SOME ([], unify (L, R) st)
          else if edge_out_of env a then NONE
          else SOME ([c], assign_head env R a st)
      | (TVar (xi, _), TVar (yi, _)) =>
          if Type_Infer.is_param xi andalso Type_Infer.is_param yi then NONE
          else SOME ([], unify (L, R) st)
      | _ => SOME ([], unify (L, R) st))
  end;

(*F7: NONE while the operator type of the obligation is a parameter, else the constraints it
  becomes*)
fun resolve_obligation (env: env) unify ({opT, dom, ran, marker}: obligation) (st: state) =
  (case Type_Infer.deref (#tye st) opT of
    T as Type ("fun", _) => SOME ([], unify (T, dom --> ran) st)
  | T as Type (a, _) =>
      if le_head env (a, "fun") then
        SOME ([{lhs = T, rhs = dom --> ran, origin = (marker, [])}], st)
      else clash 1 (K "operator not of function type")
  | T as TVar (xi, _) =>
      if Type_Infer.is_param xi then NONE
      else SOME ([], unify (T, dom --> ran) st)
  | T => SOME ([], unify (T, dom --> ran) st));

(*F6: the cycles of constraints between parameters (Tarjan), each as its parameters*)
fun param_cycles tye (cs: cstr list) =
  let
    val deref = Type_Infer.deref tye;
    fun add ({lhs, rhs, ...}: cstr) G =
      (case (deref lhs, deref rhs) of
        (X as TVar (xi, _), Y as TVar (yi, _)) =>
          if xi = yi then G
          else
            G |> Pgraph.default_node (xi, X) |> Pgraph.default_node (yi, Y)
              |> Pgraph.add_edge (xi, yi)
      | _ => G);
    val G = fold add cs Pgraph.empty;
  in
    map (map (Pgraph.get_node G)) (filter (fn xs => length xs > 1) (Pgraph.strong_conn G))
  end;

(*the reference version: full passes, then Tarjan, then the obligations*)
fun forced (env: env) : state -> state =
  let
    val unify = unify_eq env;

    fun pass (st: state) =
      let
        val _ = count_reads (#counts env) #2 (length (#cs st));
        fun go [] acc = acc
          | go (c :: cs) (kept, st, changed) =
              (case forced_step env unify c st of
                NONE => go cs (c :: kept, st, changed)
              | SOME (new, st') => go (new @ cs) (kept, st', true));
        val (kept, st', changed) = go (#cs st) ([], map_cs (K []) st, false);
      in (map_cs (K (rev kept)) st', changed) end;

    fun collapse (st: state) =
      (case param_cycles (#tye st) (#cs st) of
        [] => (st, false)
      | cycles => (fold (fn Ts => fold (fn T => unify (hd Ts, T)) (tl Ts)) cycles st, true));

    fun obligations (st: state) =
      let
        fun resolve ob (kept, st, changed) =
          (case resolve_obligation env unify ob st of
            NONE => (ob :: kept, st, changed)
          | SOME (new, st') => (kept, map_cs (fn cs => new @ cs) st', true));
        val (kept, st', changed) = fold resolve (#obls st) ([], map_obls (K []) st, false);
      in (map_obls (K (rev kept)) st', changed) end;

    fun loop st =
      let val (st1, changed1) = pass st in
        if changed1 then loop st1
        else
          let val (st2, changed2) = collapse st1 in
            if changed2 then loop st2
            else
              let val (st3, changed3) = obligations st2
              in if changed3 then loop st3 else st3 end
          end
      end;
  in loop end;


(** choice steps (C1 to C4), each round computed by a sweep **)

(*a typed bound is kept as its constraint states it, so that the round that assigned it is found*)
type pinfo = {T: typ, lows: typ list, ups: typ list};

(*the graph G: the unassigned parameters with their direct typed bounds*)
fun bounds_graph (st: state) =
  let
    val deref = Type_Infer.deref (#tye st);
    fun node (X as TVar (xi, _)) = Pgraph.default_node (xi, {T = X, lows = [], ups = []}: pinfo)
      | node _ = I;
    fun add_low xi T =
      Pgraph.map_node xi (fn {T = X, lows, ups} => {T = X, lows = T :: lows, ups = ups});
    fun add_up xi T =
      Pgraph.map_node xi (fn {T = X, lows, ups} => {T = X, lows = lows, ups = T :: ups});
    fun add ({lhs, rhs, ...}: cstr) G =
      (case (deref lhs, deref rhs) of
        (X as TVar (xi, _), Y as TVar (yi, _)) =>
          G |> node X |> node Y |> Pgraph.add_edge (xi, yi)
      | (X as TVar (xi, _), _) => G |> node X |> add_up xi rhs
      | (_, Y as TVar (yi, _)) => G |> node Y |> add_low yi lhs
      | _ => raise Fail "Coercion_Prototype: a constraint without a parameter at a fixpoint");
    fun add_obligation ({opT, dom, ran, ...}: obligation) G =
      (case deref opT of
        X as TVar (xi, _) => G |> node X |> add_up xi (dom --> ran)
      | _ => G);
  in fold add_obligation (#obls st) (fold add (#cs st) Pgraph.empty) end;

(*the parameters in the types of the remaining constraints, linked where one constraint has
  both: its connected components are the parts*)
fun parts_graph env (st: state) =
  let
    fun link [] U = U
      | link (x :: ys) U =
          fold (fn y => Pgraph.default_node (y, ()) #> Pgraph.add_edge (x, y) #>
            Pgraph.add_edge (y, x)) (remove (op =) x ys) (Pgraph.default_node (x, ()) U);
  in
    fold (fn {lhs, rhs, ...} => link (map #1 (params_of env (#tye st) [lhs, rhs]))) (#cs st)
      Pgraph.empty
  end;

(*the parameters that occur only in the result part of the type of a node (section 0)*)
fun result_only env tye ({doms, result, ...}: node_entry) =
  subtract (op =) (map #1 (params_of env tye doms)) (map #1 (params_of env tye [result]));

fun node_entry (st: state) i = #1 (the (Nodetab.lookup (#nodes st) i));

(*the parameters of waiting parts; a waiting root that occurs in no constraint is a part by
  itself.  parts: the graph of the parts, which is read only when there is a waiting root*)
fun waiting_params env (parts: unit -> unit Pgraph.T) (st: state) =
  (case
    maps (fn {dom, ran, ...} => map #1 (params_of env (#tye st) [dom, ran])) (#obls st) @
    maps (result_only env (#tye st) o node_entry st) (open_nodes (#nodes st))
   of
    [] => Vartab.empty
  | roots =>
      let val U = fold (fn x => Pgraph.default_node (x, ())) roots (parts ())
      in Vartab.make_set (Pgraph.all_succs U roots) end);

(*the types of a node: T, the types its operands are expected at, its result*)
fun node_types ({headT, doms, result, ...}: node_entry) = headT :: result :: doms;

(*the types under which the index of the undecided nodes holds a node (11.4): its types and the
  answers of inst in its stamp*)
fun index_types (entry, Open (SOME (_, reads), _)) = node_types entry @ map #2 reads
  | index_types (entry, _) = node_types entry;

fun node_params env tye node = map #1 (params_of env tye (index_types node));

(*11.4: an undecided node is examined again only when it is marked or its stamp changed since its
  last examination: its type, or the answer of inst to a type it asked*)
fun due_again ({params, ...}: tables) tye ({headT, ...}: node_entry, Open (stamp, marked)) =
      marked orelse
        (case stamp of
          NONE => true
        | SOME (T, reads) =>
            T <> norm_typ tye headT orelse
              exists (fn (A, U) =>
                norm_typ tye (Term.map_atyps (fn B as TVar (xi, _) =>
                  the_default B (Vartab.lookup params xi) | B => B) A) <> U) reads)
  | due_again _ _ (_, Done _) = false;

(*11.4: a fixpoint examines node i when it is undecided and due again, and no parameter of its type
  but those only in its result part is blocked (in a remaining subtype constraint or in a waiting
  part); the types that inst read block nothing*)
fun examined env tables tye blocked (nodes: nodes) i =
  (case Nodetab.lookup nodes i of
    SOME (node as (entry as {headT, ...}, Open _)) =>
      due_again tables tye node andalso
        let val only = result_only env tye entry in
          params_of env tye [headT] |> forall (fn (xi, _) =>
            member (op =) only xi orelse not (blocked xi))
        end
  | _ => false);

(*the nodes a fixpoint examines, by a sweep (D15)*)
fun due_nodes (env: env) (st: state) =
  let
    val tye = #tye st;
    val waiting = waiting_params env (fn () => parts_graph env st) st;
    val constrained =
      fold (fn {lhs, rhs, ...} => fold (Vartab.insert_set o #1) (params_of env tye [lhs, rhs]))
        (#cs st) Vartab.empty;
    fun blocked xi = Vartab.defined constrained xi orelse Vartab.defined waiting xi;
    val ids = open_nodes (#nodes st);
  in
    count (#node_looks (#counts env)) (length ids);
    filter (examined env (#tables st) tye blocked (#nodes st)) ids
  end;

(*the typed bounds of a parameter in G, as their constraints state them*)
fun typed_lows G x = #lows (Pgraph.get_node G x): typ list;
fun typed_ups G x = maps (#ups o Pgraph.get_node G) (Pgraph.all_succs G [x]): typ list;

(*the parameters below and above x in G*)
fun below G x = remove (op =) x (Pgraph.all_preds G [x]);
fun above G x = remove (op =) x (Pgraph.all_succs G [x]);

(*the parameters of the part of x*)
fun part_of U x = if Pgraph.defined U x then Pgraph.all_succs U [x] else [x];

(*the parameters that earlier rounds selected, each with its round and its step (1, 2 or 3)*)
type chosen = (int * int) Vartab.table;

(*the operations of a round on the state of either solver*)
type 'st ops =
 {tye: 'st -> typ Vartab.table,
  assign: typ -> string -> 'st -> 'st,  (*a parameter gets a head applied to new parameters*)
  forced: 'st -> 'st};

(*the parameters a round selects, and what it reads about them*)
type selection =
 {step: int,  (*1, 2, 3: C1, C2, C3*)
  selected: indexname list,
  param: indexname -> typ,
  candidates: indexname -> string list * (string -> bool),  (*the heads that condition 1 leaves,
    in the order of heads_above (C1) or heads_below (C2, C3), and conditions 2 and 3 on one of
    them*)
  bounds: indexname -> typ list,  (*the typed bounds on the side the round comes from*)
  part: indexname -> indexname list};

(*the candidates of a selected parameter, by conditions 1 to 3*)
fun candidates_of ({candidates, ...}: selection) x =
  let val (hs, fits) = candidates x in filter fits hs end;

(*one round of choice steps: the new state*)
fun round (env: env) (ops: 'st ops) (chosen: chosen)
    ({step, selected, param, candidates, bounds, part}: selection) (st: 'st) =
  let
    val {trials, heads, ...} = #counts env;
    val tye = #tye ops st;
    val le = le_head env;
    val upward = step = 1;
    val le' = if upward then le else le o swap;

    (*the heads that condition 1 leaves for x, each with the test of conditions 2 and 3, which is
      made at most once, when it is asked for; they come in an order that extends le', as
      heads_above and heads_below give them*)
    fun tests x =
      let val (hs, fits) = candidates x
      in map (fn h => (h, once (fn () => fits h))) hs end;

    (*the extremal heads that pass: a head beyond one already found is not asked*)
    fun extremal passes hs =
      rev (fold (fn (h, test) => fn found =>
        (count heads (length found);
         if exists (fn g => le' (g, h)) found then found
         else if passes (h, test) then h :: found
         else found)) hs []);

    fun var_string x = typ_string env tye (param x);

    (*the round and step that assigned a bound*)
    fun chosen_of (TVar (xi, _)) =
          (case Vartab.lookup chosen xi of
            SOME r => SOME r
          | NONE => Option.mapPartial chosen_of (Vartab.lookup tye xi))
      | chosen_of _ = NONE;

    (*the bounds without a common head on the side of the selected parameter, when one earlier
      round of the opposite direction assigned them all: then the rule chose the types that
      clash, not the user*)
    fun chosen_conflict upward bounds =
      let
        fun common (T, U) =
          if upward then exists (fn h => le (head_of tye U, h)) (heads_above env (head_of tye T))
          else exists (fn h => le (h, head_of tye U)) (heads_below env (head_of tye T));
        val conflicting = filter (fn T => exists (fn U => not (common (T, U))) bounds) bounds;
        val steps = if upward then [2, 3] else [1];
      in
        (case map chosen_of conflicting of
          rs as SOME (n, _) :: _ =>
            if forall (fn SOME (n', step) => n' = n andalso member (op =) steps step
              | NONE => false) rs
            then SOME conflicting else NONE
        | _ => NONE)
      end;

    fun assign_all values st' =
      #forced ops (fold (fn (x, h) => #assign ops (param x) h) values st');
    (*the guard (6) ends the inference; it is not "no fit"*)
    fun attempt values =
      (count trials 1; SOME (in_trial env (assign_all values) st))
        handle CLASH (code, msg) => if code = 6 then clash code msg else NONE;
    val choices = map (fn x => (x, tests x)) selected;
    val least = map (apsnd (extremal (fn (_, test) => test ()))) choices;
    val unique = forall (fn (_, hs) => length hs = 1) least;
    val types = commas o map (typ_string env tye);
    fun none x =
      let val bounds = bounds x in
        (case chosen_conflict upward bounds of
          SOME Ts =>
            clash 4 (fn () => "the types chosen in one round conflict: " ^ types Ts)
        | NONE =>
            clash (if upward then 2 else 3) (fn () =>
              (if upward then "no common supertype of "
               else "no type fits all uses of a variable: ") ^ types bounds))
      end;
  in
    (case (if unique then attempt (map (apsnd hd) least) else NONE) of
      SOME st' => st'
    | NONE =>
        let
          (*the extremal fitting candidates*)
          fun fits x (h, test) = test () andalso is_some (attempt [(x, h)]);
          fun fitting (x, hs) =
            (case extremal (fits x) hs of
              [h] => (x, h)
            | [] => none x
            | hs' =>
                clash 4 (fn () =>
                  "ambiguous type: " ^ commas_quote hs' ^ " are all " ^
                    (if upward then "least" else "greatest") ^ " candidates"));
          (*every selected parameter is tried; the round fails with the error of the least
            class, of the first parameter that has one*)
          val results =
            choices |> map (fn choice =>
              Exn.Res (fitting choice)
                handle exn as CLASH (code, _) =>
                  if code = 6 then Exn.reraise exn else Exn.Exn exn);
          val _ =
            (case
              fold (fn Exn.Exn (CLASH (failure as (code, _))) =>
                  (fn SOME (least as (code', _)) =>
                      SOME (if code < code' then failure else least)
                    | NONE => SOME failure)
                | _ => I) results NONE
             of
              SOME (code, msg) => clash code msg
            | NONE => ());
          val values = map_filter Exn.get_res results;
          fun conflicting values' =
            clash 4 (fn () =>
              "the types chosen in one round conflict: " ^
                commas (map (fn (x, h) => var_string x ^ " := " ^ quote h) values'));
          (*the values of the first part whose values do not fit together; all values when
            each part fits alone (an operator obligation can join two parts)*)
          fun conflict [] = conflicting values
            | conflict (rest as (x, _) :: _) =
                let
                  val part = Vartab.make_set (part x);
                  val (inside, outside) = List.partition (Vartab.defined part o #1) rest;
                in if is_some (attempt inside) then conflict outside else conflicting inside end;
        in
          (count trials 1; in_trial env (assign_all values) st)
            handle CLASH (code, msg) => if code = 6 then clash code msg else conflict values
        end)
  end;

(*under the trace: the step of a round and how many parameters it selects*)
fun trace_round (env: env) n ({step, selected, ...}: selection) =
  if Config.get (#ctxt env) trace then
    tracing ("coercion prototype: round " ^ string_of_int (n + 1) ^ ", C" ^ string_of_int step ^
      ", " ^ string_of_int (length selected) ^ " selected")
  else ();

(*a fixpoint as a sweep of G sees it, from the definitions of 7.6: what the rounds of the
  reference version read, and what T14 (b) compares the maintained data with*)
type sweep =
 {G: pinfo Pgraph.T,
  parts: unit -> unit Pgraph.T,  (*the graph U of the parts, made when first asked for*)
  waiting: Vartab.set,  (*the parameters of waiting parts*)
  is_var: indexname -> bool,
  has_low: indexname -> bool,
  has_up: indexname -> bool,
  selects: int -> indexname -> bool,  (*C1, C2, C3 select a parameter of G*)
  head_set: indexname -> string list};  (*of a parameter with a typed upper bound*)

fun sweep (env: env) (st: state) : sweep =
  let
    val tye = #tye st;
    val G = bounds_graph st;
    val parts = once (fn () => parts_graph env st);
    val waiting = waiting_params env parts st;
    (*what a walk of G reaches is read, and so are the types of the variables*)
    fun reached xs = (count_reads (#counts env) #1 (length xs); xs);
    val vars = once (fn () => (reached (#var_types st); var_params env st));
    fun is_var x = Vartab.defined (vars ()) x;
    (*the parameters with a typed lower bound at or below them, and those with a typed upper bound
      at or above them: one walk of G each*)
    fun reaching walk bounds =
      once (fn () =>
        Vartab.make_set (reached (walk G (filter (not o null o bounds o Pgraph.get_node G)
          (Pgraph.keys G)))));
    val with_low = reaching Pgraph.all_succs #lows;
    val with_up = reaching Pgraph.all_preds #ups;
    fun has_low x = Vartab.defined (with_low ()) x;
    fun has_up x = Vartab.defined (with_up ()) x;
    fun selects step x =
      not (Vartab.defined waiting x) andalso
        (case step of
          1 =>
            not (null (typed_lows G x)) andalso
              not (exists has_low (Pgraph.immediate_preds G x))
        | 2 => is_var x andalso has_up x andalso not (exists is_var (reached (below G x)))
        | _ => has_up x andalso null (Pgraph.immediate_preds G x));
    fun head_set x =
      let val ups = map (head_of tye) (reached (typed_ups G x))
      in filter (fn h => forall (fn u => le_head env (h, u)) ups) (heads_below env (hd ups)) end;
  in
    {G = G, parts = parts, waiting = waiting, is_var = is_var, has_low = has_low, has_up = has_up,
     selects = selects, head_set = head_set}
  end;

(*the selection of a round by a sweep of G;
  NONE: no choice step selects a parameter*)
fun sweep_selection (env: env) (st: state) : selection option =
  let
    val {region_visits, ...} = #counts env;
    fun reached xs = (count_reads (#counts env) #1 (length xs); xs);
    val _ = reached (#cs st);
    val {G, parts, selects, head_set, ...} = sweep env st;
    val tye = #tye st;
    val info = Pgraph.get_node G;
    fun sort_of x = (case #T (info x) of TVar (_, S) => S | _ => []);
    val all_ups = map (head_of tye) o reached o typed_ups G;
    val le = le_head env;

    fun c1_candidates x =
      let
        val lows = map (head_of tye) (typed_lows G x);
        val region = reached (below G x);
        val _ = count region_visits (length region);
        fun leaves_room h p =
          let val ups = all_ups p in
            exists (fn g => admits env g (sort_of p) andalso forall (fn u => le (g, u)) ups)
              (heads_below env h)
          end;
      in
        (filter (fn h => forall (fn l => le (l, h)) lows) (heads_above env (hd lows)),
         fn h => admits env h (sort_of x) andalso forall (leaves_room h) region)
      end;

    fun c23_candidates x =
      let
        val region = reached (above G x);
        val _ = count region_visits (length region);
        fun leaves_room h p =
          let val ups' = all_ups p in
            exists (fn g => admits env g (sort_of p) andalso forall (fn u => le (g, u)) ups')
              (heads_above env h)
          end;
      in
        (head_set x,
         fn h =>
          admits env h (sort_of x) andalso
          forall (leaves_room h) (filter (not o null o sort_of) region))
      end;

    fun step_of n selected =
      SOME {step = n, selected = selected, param = #T o info,
        candidates = if n = 1 then c1_candidates else c23_candidates,
        bounds = if n = 1 then typed_lows G else typed_ups G,
        part = fn x => part_of (parts ()) x};

    fun first [] = NONE
      | first (n :: ns) =
          (case filter (selects n) (Pgraph.keys G) of
            [] => first ns
          | selected => step_of n selected);
  in first [1, 2, 3] end;

fun reference_ops (env: env) : state ops =
  {tye = fn st: state => #tye st, assign = assign_head env, forced = forced env};

(*what a batch with deferred nodes adds to a solver (11.4, 11.5): the examination at a fixpoint
  (true: it applied an answer, and the forced steps go on), and the final round when no choice
  step selects a parameter*)
type 'st node_steps = {examination: 'st -> bool * 'st, final_round: 'st -> 'st};

(*at: called at each fixpoint from which another solver can go on, with the round, the parameters
  chosen so far and the state*)
fun solve_by (env: env) (nodes: state node_steps option) at =
  let
    (*the examinations on a state at a fixpoint of the forced steps*)
    fun examinations st1 =
      (case Option.map (fn {examination, ...} => examination st1) nodes of
        SOME (true, st2) => fixpoint st2
      | SOME (false, st2) => st2
      | NONE => st1)
    and fixpoint st = examinations (forced env st);
    (*settle: fixpoint, or examinations for a state that a round or a final round returns, which
      is at a fixpoint of the forced steps*)
    fun rounds settle n chosen st =
      let
        val st1 = settle st;
        val _ = at (n, chosen, st1);
        val final_round =
          (case nodes of
            SOME {final_round, ...} =>
              if null (open_nodes (#nodes st1)) then NONE else SOME final_round
          | NONE => NONE);
      in
        if null (#cs st1) andalso null (#obls st1) andalso is_none final_round then st1
        else
          (case sweep_selection env st1 of
            SOME (sel as {step, selected, ...}) =>
              let
                val _ = trace_round env n sel;
                val st2 = round env (reference_ops env) chosen sel st1;
              in
                count (#rounds (#counts env)) 1;
                rounds examinations (n + 1)
                  (fold (fn x => Vartab.update (x, (n, step))) selected chosen) st2
              end
          | NONE =>
              if is_some final_round then rounds examinations n chosen (the final_round st1)
              else if not (null (#obls st1)) then
                (*the default of waiting operators: they are functions*)
                rounds fixpoint n chosen
                  (fold (fn {opT, dom, ran, ...} => unify_eq env (opT, dom --> ran))
                    (#obls st1) st1)
              else
                (*C4: no parameter has a typed bound*)
                rounds fixpoint n chosen
                  (fold (fn {lhs, rhs, ...} => unify_eq env (lhs, rhs)) (#cs st1) st1))
      end;
  in rounds fixpoint 0 Vartab.empty end;

fun solve env = solve_by env NONE (K ());


(** the incremental solver (7.5; 7.6 "how these rounds are computed") **)

(* its state *)

(*a write to the state; the maintained data take in the writes when the log is applied*)
datatype write =
  Added of int |
  Removed of int * cstr |
  Assigned of indexname |
  Obligation_Added of int |
  Obligation_Resolved of int * obligation |
  Node_Added of int list |
  Node_Stamped of int list * typ list |  (*with the types it was indexed under*)
  Node_Closed of int list * typ list |  (*decided, or dropped from the copy of a final round; with
    the types it was indexed under*)
  Variables_Added of typ list;  (*types whose parameters are variables' parameters (draft 4.2)*)

type maintained =
 {held: (indexname * indexname) Inttab.table,
    (*the constraints between two parameters held at the last application of the log*)
  succs: Inttab.set Vartab.table,  (*a parameter: the held constraints from it to a parameter*)
  preds: Inttab.set Vartab.table,  (*to it from a parameter*)
  lower: Vartab.set,
  upper: Vartab.set,
  counters: (int * int * int) Vartab.table,  (*for C1, C2, C3*)
  head_sets: string list Vartab.table,  (*none: every head*)
  vars: Vartab.set,  (*the variables' parameters*)
  marks: Vartab.set,  (*the parameters of waiting parts*)
  ready: Vartab.set * Vartab.set * Vartab.set,
  occ0: Inttab.set Vartab.table,  (*the occurrence indices at the last application*)
  oocc0: Inttab.set Vartab.table,
  nocc: Nodetab.set Vartab.table,  (*an unassigned parameter: the undecided nodes whose index types
    it occurs in*)
  touched_nodes: Nodetab.set};  (*the nodes the last application touched: the examination looks at
    these only*)

(*the constraints are never rewritten: their sides are read with the substitution*)
type fields =
 {core: state,  (*substitution, records, counters, nodes; its constraints and obligations are empty
    (on_core)*)
  cstrs: cstr Inttab.table,
  next: int,
  obls: obligation Inttab.table,  (*the waiting obligations, by their markers*)
  occ: Inttab.set Vartab.table,  (*an unassigned parameter: the constraints it occurs in*)
  oocc: Inttab.set Vartab.table,  (*the obligations it occurs in*)
  sorts: sort Vartab.table,
  work: int list * int list,  (*the worklist of constraints: its front, and its back reversed*)
  queued: Inttab.set,
  owork: int list,  (*the worklist of obligations*)
  labels: int Vartab.table,  (*the topological order of the parameters: see order_base*)
  nexts: indexname Vartab.table,
  prevs: indexname Vartab.table,
  outs: Inttab.set Vartab.table,  (*a parameter: the constraints entered into the order from it*)
  ins: Inttab.set Vartab.table,  (*to it; an entry of either may be out of date*)
  log: write list};

type fstate = {fields: fields, data: maintained};

(*the same, being edited*)
type machine =
 {core: state Unsynchronized.ref,
  cstrs: cstr Inttab.table Unsynchronized.ref,
  next: int Unsynchronized.ref,
  obls: obligation Inttab.table Unsynchronized.ref,
  occ: Inttab.set Vartab.table Unsynchronized.ref,
  oocc: Inttab.set Vartab.table Unsynchronized.ref,
  sorts: sort Vartab.table Unsynchronized.ref,
  work: (int list * int list) Unsynchronized.ref,
  queued: Inttab.set Unsynchronized.ref,
  owork: int list Unsynchronized.ref,
  labels: int Vartab.table Unsynchronized.ref,
  nexts: indexname Vartab.table Unsynchronized.ref,
  prevs: indexname Vartab.table Unsynchronized.ref,
  outs: Inttab.set Vartab.table Unsynchronized.ref,
  ins: Inttab.set Vartab.table Unsynchronized.ref,
  log: write list Unsynchronized.ref};

(*a new state from an old one, which stays as it is*)
fun edit ({fields, data}: fstate) (body: machine -> unit) : fstate =
  let
    val {core, cstrs, next, obls, occ, oocc, sorts, work, queued, owork, labels, nexts, prevs,
      outs, ins, log} = fields;
    val m: machine =
     {core = Unsynchronized.ref core, cstrs = Unsynchronized.ref cstrs,
      next = Unsynchronized.ref next, obls = Unsynchronized.ref obls,
      occ = Unsynchronized.ref occ, oocc = Unsynchronized.ref oocc,
      sorts = Unsynchronized.ref sorts, work = Unsynchronized.ref work,
      queued = Unsynchronized.ref queued, owork = Unsynchronized.ref owork,
      labels = Unsynchronized.ref labels, nexts = Unsynchronized.ref nexts,
      prevs = Unsynchronized.ref prevs, outs = Unsynchronized.ref outs,
      ins = Unsynchronized.ref ins, log = Unsynchronized.ref log};
    val _ = body m;
  in
    {fields =
      {core = ! (#core m), cstrs = ! (#cstrs m), next = ! (#next m), obls = ! (#obls m),
       occ = ! (#occ m), oocc = ! (#oocc m), sorts = ! (#sorts m), work = ! (#work m),
       queued = ! (#queued m), owork = ! (#owork m), labels = ! (#labels m),
       nexts = ! (#nexts m), prevs = ! (#prevs m), outs = ! (#outs m), ins = ! (#ins m),
       log = ! (#log m)},
     data = data}
  end;

fun core_of ({fields, ...}: fstate) = #core fields;

(*the state as the reference version keeps it: for its sweeps*)
fun reference_view ({core, cstrs, obls, ...}: fields) : state =
  map_obls (K (Inttab.fold (cons o #2) obls [])) (map_cs (K (Inttab.fold (cons o #2) cstrs [])) core);

fun deref_param tye xi = Type_Infer.deref tye (TVar (xi, []));

fun occurrences tab xi = the_default Inttab.empty (Vartab.lookup tab xi);
fun node_occurrences tab xi = the_default Nodetab.empty (Vartab.lookup tab xi);

(*the topological order of the parameters is a circular list that starts after the element
  order_base; the place of an element is its label minus the label of order_base, modulo
  order_size (Dietz and Sleator)*)
val order_base: indexname = ("", ~1);
val order_size = 1152921504606846976;  (*2^60: above the square of the number of elements*)
val order_step = 1073741824;  (*2^30: between a new first or last element and the next*)

fun order_rank labels x =
  (the (Vartab.lookup labels x) - the (Vartab.lookup labels order_base)) mod order_size;


(* the occurrence index and the worklists *)

fun add_occ (env: env) (m: machine) tab id (xi, S) =
  if Inttab.defined (occurrences (! tab) xi) id then ()
  else
    (count (#index_updates (#counts env)) 1;
     tab := Vartab.map_default (xi, Inttab.empty) (Inttab.insert_set id) (! tab);
     #sorts m := Vartab.update (xi, S) (! (#sorts m)));

fun del_occ (env: env) tab id xi =
  if Inttab.defined (occurrences (! tab) xi) id then
    (count (#index_updates (#counts env)) 1;
     tab := Vartab.map_entry xi (Inttab.remove_set id) (! tab))
  else ();

(*the remaining constraints and waiting obligations xi occurs in; a size takes constant time*)
fun count_occ (m: machine) xi =
  Inttab.size (occurrences (! (#occ m)) xi) + Inttab.size (occurrences (! (#oocc m)) xi);

(*a new constraint is looked at next; one that an assignment puts back, after the others*)
fun push (m: machine) back id =
  if Inttab.defined (! (#queued m)) id then ()
  else
    let val (front, rear) = ! (#work m) in
      #work m := (if back then (front, id :: rear) else (id :: front, rear));
      #queued m := Inttab.insert_set id (! (#queued m))
    end;

fun pop (m: machine) =
  (case ! (#work m) of
    (id :: front, rear) =>
      (#work m := (front, rear); #queued m := Inttab.remove_set id (! (#queued m)); SOME id)
  | ([], []) => NONE
  | ([], rear) => (#work m := (rev rear, []); pop m));

fun add_constraint (env: env) (m: machine) (c as {lhs, rhs, ...}: cstr) =
  let val id = ! (#next m) in
    #next m := id + 1;
    #cstrs m := Inttab.update_new (id, c) (! (#cstrs m));
    List.app (add_occ env m (#occ m) id) (params_of env (#tye (! (#core m))) [lhs, rhs]);
    #log m := Added id :: ! (#log m);
    push m false id
  end;

fun remove_constraint (env: env) (m: machine) id =
  let val c as {lhs, rhs, ...} = the (Inttab.lookup (! (#cstrs m)) id) in
    #cstrs m := Inttab.delete id (! (#cstrs m));
    List.app (del_occ env (#occ m) id o #1) (params_of env (#tye (! (#core m))) [lhs, rhs]);
    #log m := Removed (id, c) :: ! (#log m)
  end;

fun add_obligation (env: env) (m: machine) (ob as {opT, dom, ran, marker}: obligation) =
  (#obls m := Inttab.update_new (marker, ob) (! (#obls m));
   List.app (add_occ env m (#oocc m) marker)
     (params_of env (#tye (! (#core m))) [opT, dom, ran]);
   #log m := Obligation_Added marker :: ! (#log m);
   #owork m := marker :: ! (#owork m));

fun remove_obligation (env: env) (m: machine) id =
  let val ob as {opT, dom, ran, ...} = the (Inttab.lookup (! (#obls m)) id) in
    #obls m := Inttab.delete id (! (#obls m));
    List.app (del_occ env (#oocc m) id o #1)
      (params_of env (#tye (! (#core m))) [opT, dom, ran]);
    #log m := Obligation_Resolved (id, ob) :: ! (#log m)
  end;

(*7.6, the direction of a merge: of two parameters, the one that occurs in fewer remaining
  constraints and waiting obligations is assigned*)
fun unify (env: env) (m: machine) =
  unify_eq_by env (fn (xi, yi) => count_occ m xi <= count_occ m yi);

(*y, which is not in the order, comes right after x.  Before, the labels of the elements after x
  are spread evenly, as far as the first element whose label lies more than j * j after that of x,
  where it is the j-th after x.  Then y takes the middle of the gap after x; a new first or last
  element stays order_step away from its neighbour while the gap allows.*)
fun insert_after (env: env) (m: machine) x y =
  let
    val {order_updates, ...} = #counts env;
    val labels = #labels m;
    fun label z = the (Vartab.lookup (! labels) z);
    fun next z = the (Vartab.lookup (! (#nexts m)) z);
    val l = label x;
    fun gap z = if z = x then order_size else (label z - l) mod order_size;
    fun span j z = if gap z > j * j then (j, gap z) else span (j + 1) (next z);
    val (j, width) = span 1 (next x);
    fun spread k z =
      if k = j then ()
      else
        (count order_updates 1;
         labels := Vartab.update (z, (l + k * width div j) mod order_size) (! labels);
         spread (k + 1) (next z));
    val _ = spread 1 (next x);
    val x' = next x;
    val place =
      if (x = order_base) = (x' = order_base) orelse gap x' <= 2 * order_step then gap x' div 2
      else if x = order_base then gap x' - order_step
      else order_step;
  in
    count order_updates 1;
    labels := Vartab.update (y, (l + place) mod order_size) (! labels);
    #nexts m := (! (#nexts m) |> Vartab.update (x, y) |> Vartab.update (y, x'));
    #prevs m := (! (#prevs m) |> Vartab.update (x', y) |> Vartab.update (y, x))
  end;

(*x leaves the order; the constraints entered at it stay*)
fun unlink (m: machine) x =
  (case Vartab.lookup (! (#nexts m)) x of
    NONE => ()
  | SOME n =>
      let val p = the (Vartab.lookup (! (#prevs m)) x) in
        #nexts m := (! (#nexts m) |> Vartab.delete x |> Vartab.update (p, n));
        #prevs m := (! (#prevs m) |> Vartab.delete x |> Vartab.update (n, p));
        #labels m := Vartab.delete x (! (#labels m))
      end);

(*after an operation on the core that may have assigned some of the candidates: the occurrence
  index, the worklists (7.5), the order, the log*)
fun note_assigned (env: env) (m: machine) tye0 candidates =
  let
    val {merge_entries, looks, ...} = #counts env;
    val tye = #tye (! (#core m));
    val assigned =
      filter (fn xi => not (Vartab.defined tye0 xi) andalso Vartab.defined tye xi) candidates;

    (*7.5: the constraints of xi a forced step may now apply to, and its obligations*)
    fun requeue xi =
      let
        val T = deref_param tye xi;
        fun top X = (case Type_Infer.deref tye0 X of TVar (yi, _) => yi = xi | _ => false);
        fun again (id, ()) () =
          (case (count looks 1; Inttab.lookup (! (#cstrs m)) id) of
            NONE => ()
          | SOME {lhs, rhs, ...} =>
              let
                val left = top lhs;
                val other = Type_Infer.deref tye (if left then rhs else lhs);
                val back =
                  (left orelse top rhs) andalso
                    (case T of
                      Type (a, _) =>
                        not (Type_Infer.is_paramT other) orelse
                        not (if left then edge_out_of env a else edge_into env a)
                    | _ => true);
              in
                if back then
                  (if Type_Infer.is_paramT T andalso Type_Infer.is_paramT other
                   then count merge_entries 1 else ();
                   push m true id)
                else ()
              end);
        fun again_obligation (id, ()) () =
          (case (count looks 1; Inttab.lookup (! (#obls m)) id) of
            SOME {opT, ...} => if top opT then #owork m := id :: ! (#owork m) else ()
          | NONE => ());
      in
        Inttab.fold again (occurrences (! (#occ m)) xi) ();
        Inttab.fold again_obligation (occurrences (! (#oocc m)) xi) ()
      end;

    (*a parameter without a place that an assigned one with a place now reads as (by a merge,
      or created by the unification with sorts) takes the place of the one that occurs in more
      remaining constraints*)
    val inherited =
      fold (fn xi =>
        (case (Vartab.defined (! (#labels m)) xi, deref_param tye xi) of
          (true, TVar (n, _)) =>
            if Vartab.defined (! (#labels m)) n orelse not (Type_Infer.is_param n) then I
            else
              Vartab.map_default (n, (count_occ m xi, xi))
                (fn (k, x) => if count_occ m xi > k then (count_occ m xi, xi) else (k, x))
        | _ => I)) assigned Vartab.empty;

    (*the constraints and obligations of xi now contain the parameters of its value*)
    fun move xi =
      let
        val ps = params_of env tye [TVar (xi, [])];
        fun copy tab (id, ()) () = List.app (add_occ env m tab id) ps;
      in
        Inttab.fold (copy (#occ m)) (occurrences (! (#occ m)) xi) ();
        Inttab.fold (copy (#oocc m)) (occurrences (! (#oocc m)) xi) ();
        #occ m := Vartab.delete_safe xi (! (#occ m));
        #oocc m := Vartab.delete_safe xi (! (#oocc m))
      end;
  in
    List.app requeue assigned;
    List.app move assigned;
    Vartab.fold (fn (n, (_, x)) => fn () => insert_after env m x n) inherited ();
    assigned |> List.app (fn xi =>
      (unlink m xi;
       #outs m := Vartab.delete_safe xi (! (#outs m));
       #ins m := Vartab.delete_safe xi (! (#ins m))));
    #log m := fold (cons o Assigned) assigned (! (#log m))
  end;

(*an operation on the core, with the types whose parameters it may assign; the constraints and
  obligations it generates (the application of a decision, 11.4) enter the state*)
fun on_core_with (env: env) (m: machine) f =
  let
    val core0 = ! (#core m);
    val tye0 = #tye core0;
    val (core1, Ts) = f core0;
    val candidates = map #1 (params_of env tye0 Ts);
    val _ = #core m := map_cs (K []) (map_obls (K []) core1);
  in
    note_assigned env m tye0 candidates;
    List.app (add_constraint env m) (rev (#cs core1));
    List.app (add_obligation env m) (rev (#obls core1))
  end;

(*an operation on the core that may assign parameters of the types Ts*)
fun on_core env m Ts f = on_core_with env m (fn core => (f core, Ts));


(* F6: the maintained topological order *)

(*the other end of the constraint id entered at x, read with the substitution; NONE: it is no
  longer a constraint from x to a parameter (forward), or to x from a parameter, that has entered
  the order*)
fun other_end (m: machine) current forward x id =
  if id = current orelse Inttab.defined (! (#queued m)) id then NONE
  else
    (case Inttab.lookup (! (#cstrs m)) id of
      SOME {lhs, rhs, ...} =>
        let val tye = #tye (! (#core m)) in
          (case (Type_Infer.deref tye lhs, Type_Infer.deref tye rhs) of
            (L as TVar (a, _), R as TVar (b, _)) =>
              if a = b orelse not (Type_Infer.is_paramT L andalso Type_Infer.is_paramT R) then NONE
              else if forward then (if a = x then SOME b else NONE)
              else if b = x then SOME a
              else NONE
          | _ => NONE)
        end
    | NONE => NONE);

datatype search =
  Cycle of indexname list |
  (*the parameters visited forward and backward, and the least forward one with a constraint left*)
  Reached of indexname Vartab.table * indexname Vartab.table * indexname option;

(*the two-way search of Haeupler, Kavitha, Mathew, Sen and Tarjan (their sections 3 and 6), for the
  constraint current from v to w that enters against the order: forward from w and backward
  from v.  A step traverses a constraint from the least forward parameter that has one left, and
  one to the greatest backward parameter that has one left, while the former lies below the
  latter.*)
fun two_way_search (env: env) (m: machine) current (v, w) =
  let
    val {cycle_steps, ...} = #counts env;
    val rank = order_rank (! (#labels m));
    fun side forward (a, b) = if forward then a else b;
    (*for each direction: the visited parameters, each with the one it was reached from; their
      constraints not yet traversed; those with a constraint left, by rank*)
    val visited = (Unsynchronized.ref Vartab.empty, Unsynchronized.ref Vartab.empty);
    val rest = (Unsynchronized.ref Vartab.empty, Unsynchronized.ref Vartab.empty);
    val live = (Unsynchronized.ref Inttab.empty, Unsynchronized.ref Inttab.empty);
    fun entered forward = side forward (#outs m, #ins m);

    (*the next constraint of x to traverse; the entries out of date before it are dropped*)
    fun peek forward x =
      let
        val r = side forward rest;
        val ids = occurrences (! r) x;
      in
        (case Inttab.min ids of
          NONE => NONE
        | SOME (id, ()) =>
            (case other_end m current forward x id of
              SOME y => SOME (id, y)
            | NONE =>
                (count cycle_steps 1;
                 r := Vartab.update (x, Inttab.delete id ids) (! r);
                 entered forward := Vartab.map_entry x (Inttab.remove_set id) (! (entered forward));
                 peek forward x)))
      end;
    fun set_live forward x =
      let val l = side forward live in
        l := (if is_some (peek forward x) then Inttab.update (rank x, x) else
          Inttab.delete_safe (rank x)) (! l)
      end;
    fun visit forward from x =
      (side forward visited := Vartab.update (x, from) (! (side forward visited));
       side forward rest :=
         Vartab.update (x, occurrences (! (entered forward)) x) (! (side forward rest));
       set_live forward x);
    fun traverse forward x =
      let val (id, y) = the (peek forward x) in
        count cycle_steps 1;
        side forward rest := Vartab.map_entry x (Inttab.delete id) (! (side forward rest));
        set_live forward x;
        y
      end;
    fun seen forward = Vartab.defined (! (side forward visited));
    (*from x to where the search of its direction started*)
    fun path forward x =
      let val from = the (Vartab.lookup (! (side forward visited)) x)
      in if from = x then [x] else x :: path forward from end;

    fun loop () =
      (case (Inttab.min (! (#1 live)), Inttab.max (! (#2 live))) of
        (SOME (i, u), SOME (j, z)) =>
          if i < j then
            let
              val x = traverse true u;
              val y = traverse false z;
            in
              if seen false x then Cycle (path true u @ path false x)
              else if seen true y then Cycle (path true y @ path false z)
              (*one step reaches a new parameter from both sides: figure 7 of the paper puts it
                into both sets and goes on*)
              else if x = y then Cycle (path true u @ [x] @ path false z)
              else
                (if seen true x then () else visit true u x;
                 if seen false y then () else visit false z y;
                 loop ())
            end
          else finish ()
      | _ => finish ())
    and finish () =
      Reached (! (#1 visited), ! (#2 visited), Option.map #2 (Inttab.min (! (#1 live))));
  in visit true w w; visit false v v; loop () end;

(*after a search without a cycle.  t is the lower of v and the least forward parameter with a
  constraint left.  For t = v the forward parameters below v come right after v; otherwise the
  backward parameters above t, then the forward ones below t, come right before t.  Each group
  keeps its order.*)
fun reorder (env: env) (m: machine) v (forward, backward, least_live) =
  let
    val rank = order_rank (! (#labels m));
    val t =
      (case least_live of
        SOME x => if rank x < rank v then x else v
      | NONE => v);
    fun group pred xs =
      map #2 (sort (int_ord o apply2 #1)
        (map_filter (fn x => if pred (rank x) then SOME (rank x, x) else NONE) (Vartab.keys xs)));
    val below = group (fn i => i < rank t) forward;
    val above = if t = v then [] else group (fn i => i > rank t) backward;
    val moved = above @ below;
    val _ = List.app (unlink m) moved;
    val anchor = if t = v then v else the (Vartab.lookup (! (#prevs m)) t);
  in ignore (fold (fn x => fn a => (insert_after env m a x; x)) moved anchor) end;

(*a constraint between two parameters enters the order; the members of a cycle are unified*)
fun enter_order (env: env) (m: machine) id =
  let
    val tye = #tye (! (#core m));
    val {lhs, rhs, ...} = the (Inttab.lookup (! (#cstrs m)) id);
  in
    (case (Type_Infer.deref tye lhs, Type_Infer.deref tye rhs) of
      (TVar (v, _), TVar (w, _)) =>
        let
          fun present x = Vartab.defined (! (#labels m)) x;
          (*a parameter new to the order: below every other on the left, above on the right*)
          val _ = if present v then () else insert_after env m order_base v;
          val _ =
            if present w then ()
            else insert_after env m (the (Vartab.lookup (! (#prevs m)) order_base)) w;
          val rank = order_rank (! (#labels m));
          fun enter () =
            (#outs m := Vartab.map_default (v, Inttab.empty) (Inttab.insert_set id) (! (#outs m));
             #ins m := Vartab.map_default (w, Inttab.empty) (Inttab.insert_set id) (! (#ins m)));
        in
          if rank v < rank w then enter ()
          else
            (count (#against_order (#counts env)) 1;
             (case two_way_search env m id (v, w) of
               Cycle members =>
                 let
                   fun param x = TVar (x, the (Vartab.lookup (! (#sorts m)) x));
                   (*7.6: every other member is assigned to the one that occurs most, directly*)
                   val keep =
                     fold (fn x => fn y => if count_occ m x > count_occ m y then x else y)
                       (tl members) (hd members);
                 in
                   on_core env m (map param members)
                     (fold (fn x => unify env m (param x, param keep))
                       (remove (op =) keep members))
                 end
             | Reached reached => (reorder env m v reached; enter ())))
        end
    | _ => ())
  end;


(* the forced steps by a worklist *)

fun step_constraint (env: env) (m: machine) id =
  (case Inttab.lookup (! (#cstrs m)) id of
    NONE => ()
  | SOME (c as {lhs, rhs, ...}) =>
      let val {steps, trial_steps, in_trial, ...} = #counts env in
        count steps 1;
        if ! in_trial > 0 then count trial_steps 1 else ();
        (case forced_step env (unify env m) c (! (#core m)) of
          NONE => enter_order env m id
        | SOME (new, core') =>
            (remove_constraint env m id;
             on_core env m [lhs, rhs] (K core');
             List.app (add_constraint env m) (rev new)))
      end);

(*F7, in the order of the reference version*)
fun resolve_obligations (env: env) (m: machine) =
  let val ids = rev (sort_distinct int_ord (! (#owork m))) in
    #owork m := [];
    ids |> List.app (fn id =>
      (case Inttab.lookup (! (#obls m)) id of
        NONE => ()
      | SOME (ob as {opT, dom, ran, ...}) =>
          (count (#obligation_steps (#counts env)) 1;
           (case resolve_obligation env (unify env m) ob (! (#core m)) of
             NONE => ()
           | SOME (new, core') =>
               (remove_obligation env m id;
                on_core env m [opT, dom, ran] (K core');
                List.app (add_constraint env m) (rev new))))))
  end;

fun check_failure msg = error ("Coercion_Prototype check: " ^ msg);

(*T14 (b): at a fixpoint, a full pass of the forced steps and Tarjan's algorithm find nothing*)
fun check_forced (env: env) (m: machine) =
  let
    val core = ! (#core m);
    val tye = #tye core;
    val cs = Inttab.fold (cons o #2) (! (#cstrs m)) [];
    fun undone c = is_some (forced_step env (unify_eq env) c core) handle CLASH _ => true;
    fun waits ob = is_none (resolve_obligation env (unify_eq env) ob core) handle CLASH _ => false;
  in
    (case find_first undone cs of
      SOME {lhs, rhs, ...} =>
        check_failure ("a forced step applies at a fixpoint to " ^ typ_string env tye lhs ^
          " <: " ^ typ_string env tye rhs)
    | NONE => ());
    if null (param_cycles tye cs) then () else check_failure "a cycle remains at a fixpoint";
    if Inttab.forall (waits o #2) (! (#obls m)) then ()
    else check_failure "an obligation can be resolved at a fixpoint"
  end;

fun forced_fast (env: env) (fst: fstate) =
  edit fst (fn m =>
    let
      fun loop () =
        (case pop m of
          SOME id => (step_constraint env m id; loop ())
        | NONE => if null (! (#owork m)) then () else (resolve_obligations env m; loop ()));
    in loop (); if #check env = "against_sweep" then check_forced env m else () end);

(*the state of the generation: every constraint, obligation and node is added; vars: the variables'
  parameters; the maintained data have no other initialization*)
fun start (env: env) vars (st: state) : fstate =
  let
    val {cs, obls, nodes, ...} = st;
    val core = map_cs (K []) (map_obls (K []) st);
    val fields =
     {core = core, cstrs = Inttab.empty, next = 0, obls = Inttab.empty, occ = Vartab.empty,
      oocc = Vartab.empty, sorts = Vartab.empty, work = ([], []),
      queued = Inttab.empty, owork = [], labels = Vartab.make [(order_base, 0)],
      nexts = Vartab.make [(order_base, order_base)],
      prevs = Vartab.make [(order_base, order_base)], outs = Vartab.empty, ins = Vartab.empty,
      log = []};
    val data =
     {held = Inttab.empty, succs = Vartab.empty, preds = Vartab.empty,
      lower = Vartab.empty, upper = Vartab.empty, counters = Vartab.empty,
      head_sets = Vartab.empty, vars = vars, marks = Vartab.empty,
      ready = (Vartab.empty, Vartab.empty, Vartab.empty), occ0 = Vartab.empty,
      oocc0 = Vartab.empty, nocc = Vartab.empty, touched_nodes = Nodetab.empty};
  in
    edit {fields = fields, data = data} (fn m =>
      (List.app (add_constraint env m) (rev cs); List.app (add_obligation env m) (rev obls);
       #log m := fold_rev (cons o Node_Added) (open_nodes nodes) (! (#log m))))
  end;


(* the maintained data: applying the log *)

fun drop_log fst = edit fst (fn m => #log m := []);

fun apply_log (env: env) (fst as {fields, data}: fstate) : fstate =
  let
    val {core, cstrs, obls, occ, oocc, log, ...} = fields;
    val tye = #tye core;
    val {updates, heads, touched, waiting_steps, index_updates, node_looks, ...} = #counts env;
    val {held = held0, succs = succs0, preds = preds0, lower = lower0, upper = upper0,
      counters = counters0, head_sets = head_sets0, vars = vars0, marks = marks0,
      ready = (r1_0, r2_0, r3_0), occ0, oocc0, nocc = nocc0, ...} = data;
    (*the writes, and the constraints and obligations they touch*)
    val removed = fold (fn Removed (id, c) => Inttab.update (id, c) | _ => I) log Inttab.empty;
    val resolved =
      fold (fn Obligation_Resolved (id, ob) => Inttab.update (id, ob) | _ => I) log Inttab.empty;
    val assigned = fold (fn Assigned xi => cons xi | _ => I) log [];
    val changed_cs =
      fold (fn Added id => Inttab.insert_set id | Removed (id, _) => Inttab.insert_set id | _ => I)
        log Inttab.empty;
    val changed_os =
      fold (fn Obligation_Added id => Inttab.insert_set id
        | Obligation_Resolved (id, _) => Inttab.insert_set id | _ => I) log Inttab.empty;
    fun join tab =
      fold (fn xi => Inttab.fold (Inttab.insert_set o #1) (occurrences tab xi)) assigned;
    val touched_cs = join occ0 changed_cs;
    val touched_os = join oocc0 changed_os;
    val _ = count touched (Inttab.size touched_cs + Inttab.size touched_os);

    (*the index of the nodes takes in the assignments, then the new, the stamped and the closed
      nodes*)
    val node_at = Nodetab.lookup (#nodes core);
    val added_nodes = fold (fn Node_Added i => cons i | _ => I) log [];
    val stamped_nodes = fold (fn Node_Stamped node => cons node | _ => I) log [];
    val closed_nodes = fold (fn Node_Closed node => cons node | _ => I) log [];
    val nocc = Unsynchronized.ref nocc0;
    fun index f i p =
      (count index_updates 1;
       nocc := Vartab.map_default (p, Nodetab.empty) (f i) (! nocc));
    fun index_params Ts = map #1 (params_of env tye Ts);
    fun index_open f i =
      (case node_at i of
        SOME (node as (_, Open _)) => List.app (index f i) (node_params env tye node)
      | _ => ());
    val _ =
      assigned |> List.app (fn xi =>
        (case Vartab.lookup (! nocc) xi of
          NONE => ()
        | SOME ids =>
            (nocc := Vartab.delete xi (! nocc);
             params_of env tye [TVar (xi, [])] |> List.app (fn (p, _) =>
               Nodetab.fold (fn (i, ()) => fn () => index Nodetab.insert_set i p) ids ()))));
    val _ = List.app (index_open Nodetab.insert_set) added_nodes;
    val _ =
      stamped_nodes |> List.app (fn (i, Ts) =>
        (List.app (index Nodetab.remove_set i) (index_params Ts);
         index_open Nodetab.insert_set i));
    val _ =
      closed_nodes |> List.app (fn (i, Ts) =>
        List.app (index Nodetab.remove_set i) (index_params Ts));

    val held = Unsynchronized.ref held0;
    val succs = Unsynchronized.ref succs0;
    val preds = Unsynchronized.ref preds0;
    val lower = Unsynchronized.ref lower0;
    val upper = Unsynchronized.ref upper0;
    val counters = Unsynchronized.ref counters0;
    val head_sets = Unsynchronized.ref head_sets0;
    val vars = Unsynchronized.ref vars0;
    val marks = Unsynchronized.ref marks0;
    val r1 = Unsynchronized.ref r1_0;
    val r2 = Unsynchronized.ref r2_0;
    val r3 = Unsynchronized.ref r3_0;
    (*the parameters whose ready sets are to be judged again*)
    val dirty = Unsynchronized.ref Vartab.empty;
    fun touch x = (dirty := Vartab.insert_set x (! dirty); count updates 1);

    fun has tab x = Vartab.defined (! tab) x;
    fun counter x = the_default (0, 0, 0) (Vartab.lookup (! counters) x);
    fun map_counter x f = (counters := Vartab.update (x, f (counter x)) (! counters); touch x);
    (*C2's property*)
    fun c2_property x = has vars x orelse #2 (counter x) > 0;
    fun ends tab x = Inttab.keys (occurrences (! tab) x);
    fun upper_end id = #2 (the (Inttab.lookup (! held) id));
    fun lower_end id = #1 (the (Inttab.lookup (! held) id));

    (*propagation: the lower flag and C2's property upward, the upper flag and the head set
      downward*)
    fun set_lower x =
      if has lower x then ()
      else
        (lower := Vartab.insert_set x (! lower); touch x;
         ends succs x |> List.app (fn id =>
           let val y = upper_end id in
             map_counter y (fn (c1, c2, c3) => (c1 + 1, c2, c3)); set_lower y
           end));
    fun set_upper x =
      if has upper x then ()
      else
        (upper := Vartab.insert_set x (! upper); touch x;
         List.app (set_upper o lower_end) (ends preds x));
    fun restrict _ NONE = ()
      | restrict x (SOME hs') =
          let
            val old = Vartab.lookup (! head_sets) x;
            val new =
              (case old of
                NONE => hs'
              | SOME hs => filter (Symtab.defined (Symtab.make_set hs')) hs);
            val _ = count heads (length hs' + (case old of NONE => 0 | SOME hs => length hs));
          in
            if old = SOME new then ()
            else
              (head_sets := Vartab.update (x, new) (! head_sets); count updates 1;
               List.app (fn id => restrict (lower_end id) (SOME new)) (ends preds x))
          end;
    fun c2_change x delta =
      let
        val had = c2_property x;
        val _ = map_counter x (fn (c1, c2, c3) => (c1, c2 + delta, c3));
      in if had = c2_property x then () else c2_property_change x (not had) end
    and c2_property_change x gained =
      List.app (fn id => c2_change (upper_end id) (if gained then 1 else ~1)) (ends succs x);
    fun set_var x =
      if has vars x then ()
      else
        let val had = c2_property x in
          vars := Vartab.insert_set x (! vars); touch x;
          if had then () else c2_property_change x true
        end;

    (*what one constraint contributes.  Only one between two parameters is held: a bound with a
      head, and a waiting obligation, set a flag and shrink a head set, which leaving never undoes
      (7.6)*)
    fun enter id ({lhs, rhs, ...}: cstr) =
      (case (Type_Infer.deref tye lhs, Type_Infer.deref tye rhs) of
        (TVar (x, _), TVar (y, _)) =>
          (held := Inttab.update (id, (x, y)) (! held);
           succs := Vartab.map_default (x, Inttab.empty) (Inttab.insert_set id) (! succs);
           preds := Vartab.map_default (y, Inttab.empty) (Inttab.insert_set id) (! preds);
           map_counter y (fn (c1, c2, c3) => (if has lower x then c1 + 1 else c1, c2, c3 + 1));
           if c2_property x then c2_change y 1 else ();
           if has lower x then set_lower y else ();
           if has upper y then set_upper x else ();
           restrict x (Vartab.lookup (! head_sets) y))
      | (Type _, TVar (y, _)) => set_lower y
      | (TVar (x, _), Type (a, _)) => (set_upper x; restrict x (SOME (heads_below env a)))
      | _ => raise Fail "Coercion_Prototype: a constraint without a parameter at a fixpoint");
    fun leave id =
      (case Inttab.lookup (! held) id of
        NONE => ()
      | SOME (x, y) =>
          (held := Inttab.delete id (! held);
           succs := Vartab.map_entry x (Inttab.remove_set id) (! succs);
           preds := Vartab.map_entry y (Inttab.remove_set id) (! preds);
           map_counter y (fn (c1, c2, c3) => (if has lower x then c1 - 1 else c1, c2, c3 - 1));
           if c2_property x then c2_change y ~1 else ()));
    fun enter_obligation x = (set_upper x; restrict x (SOME (heads_below env "fun")));

    (*each leaves as it was held, then enters as it is now*)
    val _ = Inttab.fold (fn (id, ()) => fn () => leave id) touched_cs ();
    val _ =
      assigned |> List.app (fn xi =>
        if has vars xi then List.app (set_var o #1) (params_of env tye [TVar (xi, [])]) else ());
    val _ =
      log |> List.app (fn Variables_Added Ts => List.app (set_var o #1) (params_of env tye Ts)
        | _ => ());
    val _ =
      Inttab.fold (fn (id, ()) => fn () =>
        (case Inttab.lookup cstrs id of
          SOME c => enter id c
        | NONE => ())) touched_cs ();
    val _ =
      Inttab.fold (fn (id, ()) => fn () =>
        (case Inttab.lookup obls id of
          SOME {opT, ...} =>
            (case Type_Infer.deref tye opT of
              TVar (x, _) => enter_obligation x
            | _ => raise Fail "Coercion_Prototype: a waiting obligation on a type")
        | NONE => ())) touched_os ();

    (*waiting: the parts that contain a touched parameter that was marked or is a root*)
    fun roots_of ({dom, ran, ...}: obligation) = map #1 (params_of env tye [dom, ran]);
    fun is_root p =
      Inttab.exists (fn (id, ()) =>
        (count waiting_steps 1;
         (case Inttab.lookup obls id of
           SOME ob => member (op =) (roots_of ob) p
         | NONE => false))) (occurrences oocc p) orelse
      Nodetab.exists (fn (i, ()) =>
        (count waiting_steps 1; member (op =) (result_only env tye (node_entry core i)) p))
        (node_occurrences (! nocc) p);
    fun cstr_params ({lhs, rhs, ...}: cstr) = map #1 (params_of env tye [lhs, rhs]);
    fun present tab gone id =
      (case Inttab.lookup tab id of SOME x => x | NONE => the (Inttab.lookup gone id));
    val touched_params =
      Vartab.empty
      |> Inttab.fold (fn (id, ()) =>
          fold Vartab.insert_set (cstr_params (present cstrs removed id))) touched_cs
      |> Inttab.fold (fn (id, ()) =>
          fold Vartab.insert_set (roots_of (present obls resolved id))) changed_os
      |> fold (fn xi => fold (Vartab.insert_set o #1) (params_of env tye [TVar (xi, [])]))
          assigned
      |> fold (fn i => fold Vartab.insert_set (node_params env tye (the (node_at i)))) added_nodes
      |> fold (fold Vartab.insert_set o index_params o #2) closed_nodes;
    val swept = Unsynchronized.ref Vartab.empty;
    fun sweep p =
      if Vartab.defined (! swept) p then ()
      else
        let
          fun reach q part =
            if Vartab.defined part q then part
            else
              (count waiting_steps 1;
                Inttab.fold (fn (id, ()) => fn part' =>
                  (count waiting_steps 1;
                    fold reach (cstr_params (the (Inttab.lookup cstrs id))) part'))
                  (occurrences occ q) (Vartab.insert_set q part));
          val part = reach p Vartab.empty;
          val waits = Vartab.exists (is_root o #1) part;
        in
          Vartab.fold (fn (q, ()) => fn () =>
            (swept := Vartab.insert_set q (! swept);
             if waits = has marks q then ()
             else (marks := (if waits then Vartab.insert_set q else Vartab.remove_set q) (! marks);
               touch q))) part ()
        end;
    val _ =
      Vartab.fold (fn (p, ()) => fn () =>
        if Vartab.defined marks0 p orelse is_root p then sweep p else ()) touched_params ();

    (*the nodes whose examination may now be due (11.4): the new ones, the stamped ones (their
      index types may have changed with this log), those whose index types the log assigned a
      parameter of, those decisions marked, and those of the touched parameters.  A parameter that
      leaves a remaining constraint is touched; one that leaves a waiting part without a constraint
      was a root, and is touched*)
    fun nodes_of tab p = Nodetab.fold (Nodetab.insert_set o #1) (node_occurrences tab p);
    fun marked (i, _) =
      if Nodetab.defined (#nodes core) i then
        (case #1 (open_parent (count node_looks) i (#nodes core)) of
          SOME j => Nodetab.insert_set j
        | NONE => I)
      else I;  (*dropped from the copy of a final round*)
    val touched_nodes =
      Nodetab.empty
      |> fold Nodetab.insert_set added_nodes
      |> fold (Nodetab.insert_set o #1) stamped_nodes
      |> fold (nodes_of nocc0) assigned
      |> fold marked closed_nodes
      |> Vartab.fold (nodes_of (! nocc) o #1) touched_params;

    (*the ready sets*)
    fun judge x =
      let
        fun put r b = r := (if b then Vartab.insert_set x else Vartab.remove_set x) (! r);
        val (c1, c2, c3) = counter x;
        val free = not (Vartab.defined tye x) andalso not (has marks x);
      in
        put r1 (free andalso has lower x andalso c1 = 0);
        put r2 (free andalso has upper x andalso c2 = 0 andalso has vars x);
        put r3 (free andalso has upper x andalso c3 = 0)
      end;
    val _ = List.app judge assigned;
    val _ = Vartab.fold (fn (x, ()) => fn () => judge x) (! dirty) ();
  in
    {fields = #fields (drop_log fst),
     data =
      {held = ! held, succs = ! succs, preds = ! preds, lower = ! lower, upper = ! upper,
       counters = ! counters, head_sets = ! head_sets, vars = ! vars, marks = ! marks,
       ready = (! r1, ! r2, ! r3), occ0 = occ, oocc0 = oocc, nocc = ! nocc,
       touched_nodes = touched_nodes}}
  end;


(* T14 (b): the maintained data against a sweep *)

fun check_maintained (env: env) ({fields, data}: fstate) =
  let
    val st = reference_view fields;
    val tye = #tye st;
    val {lower, upper, counters, head_sets, vars, marks, ready = (r1, r2, r3), ...} = data;
    val {G, waiting, is_var, has_low, has_up, selects, head_set, ...} = sweep (uncounted env) st;
    val keys = Pgraph.keys G;
    fun has_c2 x = exists is_var (Pgraph.all_preds G [x]);
    (*each constraint counted, parallel ones separately*)
    val swept_counters =
      fold (fn {lhs, rhs, ...} =>
        (case (Type_Infer.deref tye lhs, Type_Infer.deref tye rhs) of
          (TVar (x, _), TVar (y, _)) =>
            Vartab.map_default (y, (0, 0, 0)) (fn (c1, c2, c3) =>
              (if has_low x then c1 + 1 else c1, if has_c2 x then c2 + 1 else c2, c3 + 1))
        | _ => I)) (#cs st) Vartab.empty;
    fun in_G x = Pgraph.defined G x;
    fun bool b = if b then "true" else "false";
    fun triple (a, b, c) = "(" ^ commas (map string_of_int [a, b, c]) ^ ")";
    fun differ datum x maintained swept =
      check_failure ("the " ^ datum ^ " of " ^ Term.string_of_vname x ^ ": maintained " ^
        maintained ^ ", swept " ^ swept);
    fun compare datum show x (maintained, swept) =
      if maintained = swept then () else differ datum x (show maintained) (show swept);
    val unassigned = filter_out (Vartab.defined tye);
    val params =
      distinct (op =)
        (keys @ unassigned (Vartab.keys waiting @ Vartab.keys marks @ Vartab.keys lower @
          Vartab.keys upper @ Vartab.keys counters @ Vartab.keys r1 @ Vartab.keys r2 @
          Vartab.keys r3));
    fun check_param x =
      (compare "waiting mark" bool x (Vartab.defined marks x, Vartab.defined waiting x);
       compare "lower flag" bool x (Vartab.defined lower x, in_G x andalso has_low x);
       compare "upper flag" bool x (Vartab.defined upper x, in_G x andalso has_up x);
       compare "counters" triple x
        (the_default (0, 0, 0) (Vartab.lookup counters x),
         the_default (0, 0, 0) (Vartab.lookup swept_counters x));
       compare "variable property" bool x (Vartab.defined vars x, is_var x);
       compare "C1 readiness" bool x (Vartab.defined r1 x, in_G x andalso selects 1 x);
       compare "C2 readiness" bool x (Vartab.defined r2 x, in_G x andalso selects 2 x);
       compare "C3 readiness" bool x (Vartab.defined r3 x, in_G x andalso selects 3 x);
       if in_G x andalso has_up x then
         let
           val swept = head_set x;
           val show = commas_quote;
         in
           (case Vartab.lookup head_sets x of
             NONE => differ "head set" x "every head" (show swept)
           | SOME hs =>
               if not (subset (op =) (hs, swept)) then differ "head set" x (show hs) (show swept)
               else if subset (op =) (swept, hs) then ()
               else
                 let val r = #smaller_head_set (#counts env) in
                   if is_some (! r) then ()
                   else
                     r := SOME ("Coercion_Prototype check: a run with a reading had the head set " ^
                       show hs ^ " of " ^ Term.string_of_vname x ^ ", swept " ^ show swept)
                 end)
         end
       else ());
    (*the index of the nodes: each undecided node at the parameters of its index types*)
    val swept_nocc =
      Nodetab.fold_rev (fn (i, node as (_, Open _)) =>
          fold (fn p => Vartab.map_default (p, []) (cons i)) (node_params (uncounted env) tye node)
        | _ => I) (#nodes st) Vartab.empty;
    fun check_index p =
      compare "undecided nodes" (commas o map spell_numbers) p
        (Nodetab.keys (node_occurrences (#nocc data) p), the_default [] (Vartab.lookup swept_nocc p));
    val labels = #labels fields;
    (*a constraint between two parameters: they stand in this order, and it is entered at both*)
    fun check_order (id, {lhs, rhs, ...}: cstr) =
      (case (Type_Infer.deref tye lhs, Type_Infer.deref tye rhs) of
        (TVar (x, _), TVar (y, _)) =>
          let fun entered tab z = Inttab.defined (occurrences (tab fields) z) id in
            if not (Vartab.defined labels x andalso Vartab.defined labels y) then
              differ "order" x "no place" "a place"
            else if order_rank labels x >= order_rank labels y then
              differ "order" x ("not below " ^ Term.string_of_vname y) "below"
            else if not (entered #outs x andalso entered #ins y) then
              differ "order" x "a constraint not entered" "entered"
            else ()
          end
      | _ => ());
    (*the ordered list: from order_base, each labelled parameter once, in increasing rank*)
    fun check_list x n =
      let val y = the (Vartab.lookup (#nexts fields) x) in
        if Vartab.lookup (#prevs fields) y <> SOME x then
          check_failure ("the ordered list does not lead back from " ^ Term.string_of_vname y)
        else if y = order_base then
          if n = Vartab.size labels then ()
          else check_failure "a labelled parameter is not in the ordered list"
        else if not (Vartab.defined labels y) orelse order_rank labels x >= order_rank labels y
        then check_failure ("the ordered list leaves the order of labels at " ^
          Term.string_of_vname y)
        else check_list y (n + 1)
      end;
  in
    List.app check_param params; check_list order_base 1;
    Inttab.fold (K o check_order) (#cstrs fields) ();
    List.app check_index (distinct (op =) (Vartab.keys (#nocc data) @ Vartab.keys swept_nocc))
  end;


(* rounds from the maintained data *)

fun fast_selection (env: env) ({fields, data}: fstate) : selection option =
  let
    val {core, cstrs, occ, sorts, ...} = fields;
    val tye = #tye core;
    val {held, succs, preds, head_sets, ready = (r1, r2, r3), ...} = data;
    val {region_visits, heads, sweep_reads, ...} = #counts env;
    val le = le_head env;
    fun sort_of x = the_default [] (Vartab.lookup sorts x);
    fun param x = TVar (x, sort_of x);
    fun head_set x = Vartab.lookup head_sets x;
    fun ends tab f x =
      Inttab.fold (fn (id, ()) => cons (f (the (Inttab.lookup held id)))) (occurrences tab x) [];
    (*the typed lower bounds of a parameter that C1 selects are its direct ones (7.6)*)
    fun lows x =
      rev (Inttab.fold (fn (id, ()) =>
        (case Inttab.lookup cstrs id of
          SOME {lhs, rhs, ...} =>
            (case (Type_Infer.deref tye lhs, Type_Infer.deref tye rhs) of
              (Type _, TVar (y, _)) => if y = x then cons lhs else I
            | _ => I)
        | NONE => I)) (occurrences occ x) []);
    (*an error reads the bounds and the parts from a sweep*)
    val swept = Lazy.lazy (fn () =>
      let
        val st = reference_view fields;
        val _ = count sweep_reads (length (#cs st));
      in (bounds_graph st, parts_graph env st) end);

    fun selection step set =
      let
        val upward = step = 1;
        (*condition 3, once per round over the union of the regions: the (sort, head set) pairs
          of the parameters beyond each parameter*)
        val memo = Unsynchronized.ref Vartab.empty;
        fun pairs x =
          (case Vartab.lookup (! memo) x of
            SOME ps => ps
          | NONE =>
              let
                fun add y ps =
                  (count region_visits 1;
                    union (op =) (pairs y)
                      (if upward orelse not (null (sort_of y))
                       then insert (op =) (sort_of y, head_set y) ps else ps));
                val ps = fold add (if upward then ends preds #1 x else ends succs #2 x) [];
              in memo := Vartab.update (x, ps) (! memo); ps end);
        fun leaves_room h (S, hs) =
          let
            val gs =
              (case hs of
                SOME gs => filter (fn g => if upward then le (g, h) else le (h, g)) gs
              | NONE => if upward then heads_below env h else heads_above env h);
            val _ = count heads (length gs);
          in exists (fn g => admits env g S) gs end;
        fun candidates x =
          let
            val hs =
              if upward then
                let val ls = map (head_of tye) (lows x)
                in filter (fn h => forall (fn l => le (l, h)) ls) (heads_above env (hd ls)) end
              else the (head_set x);
            val _ = count heads (length hs);
          in (hs, fn h => admits env h (sort_of x) andalso forall (leaves_room h) (pairs x)) end;
      in
        SOME
         {step = step, selected = Vartab.keys set, param = param, candidates = candidates,
          bounds = fn x =>
            let val (G, _) = Lazy.force swept
            in if upward then typed_lows G x else typed_ups G x end,
          part = fn x => part_of (#2 (Lazy.force swept)) x}
      end;
  in
    if not (Vartab.is_empty r1) then selection 1 r1
    else if not (Vartab.is_empty r2) then selection 2 r2
    else if not (Vartab.is_empty r3) then selection 3 r3
    else NONE
  end;

(*T14 (b): the type and the candidates of each selected parameter against a sweep, computed
  without counting (check_maintained has compared the selected parameters); fewer candidates only
  after a smaller head set*)
fun check_candidates (env: env) (fst: fstate) =
  let
    val env' = uncounted env;
    val smaller = is_some (! (#smaller_head_set (#counts env)));
    fun check (fast: selection) (swept: selection) x =
      let val (hs, hs') = (candidates_of fast x, candidates_of swept x) in
        if #param fast x <> #param swept x then
          check_failure ("the sort of " ^ Term.string_of_vname x ^ " is not the swept one")
        else if subset (op =) (hs, hs') andalso (smaller orelse subset (op =) (hs', hs)) then ()
        else
          check_failure ("the candidates of " ^ Term.string_of_vname x ^ ": maintained " ^
            commas_quote hs ^ ", swept " ^ commas_quote hs')
      end;
  in
    (case (fast_selection env' fst, sweep_selection env' (reference_view (#fields fst))) of
      (SOME fast, SOME swept) => List.app (check fast swept) (#selected fast)
    | _ => ())
  end;


(* the solver *)

fun fast_ops (env: env) : fstate ops =
  {tye = #tye o core_of,
   assign = fn X => fn h => fn fst =>
     edit fst (fn m => on_core env m [X] (assign_head env X h)),
   forced = forced_fast env};

(*the nodes a fixpoint examines: of those the log touched, from the maintained data; under T14 (c)
  by a sweep, and under T14 (b) compared with it*)
fun examined_nodes (env: env) ({fields, data}: fstate) =
  let
    val {core, occ, ...} = fields;
    val {marks, touched_nodes, ...} = data;
    fun maintained () =
      let
        fun blocked xi = not (Inttab.is_empty (occurrences occ xi)) orelse Vartab.defined marks xi;
        val ids = Nodetab.keys touched_nodes;
      in
        count (#node_looks (#counts env)) (length ids);
        filter (examined env (#tables core) (#tye core) blocked (#nodes core)) ids
      end;
    val ints = commas o map spell_numbers;
  in
    (case #check env of
      "rounds_by_sweep" => due_nodes env (reference_view fields)
    | "against_sweep" =>
        let val (ids, swept) = (maintained (), due_nodes (uncounted env) (reference_view fields)) in
          if ids = swept then ids
          else
            check_failure ("the nodes a fixpoint examines: maintained " ^ ints ids ^ ", swept " ^
              ints swept)
        end
    | _ => maintained ())
  end;

fun fast_rounds (env: env) (nodes: fstate node_steps option) =
  let
    val by_sweep = #check env = "rounds_by_sweep";
    val against_sweep = #check env = "against_sweep";
    fun rounds n chosen fst =
      let
        val fst1 = forced_fast env fst;
        val fst2 = if by_sweep then drop_log fst1 else apply_log env fst1;
        val _ =
          if against_sweep then (check_maintained env fst2; check_candidates env fst2) else ();
      in
        (case Option.map (fn {examination, ...} => examination fst2) nodes of
          SOME (true, fst3) => rounds n chosen fst3
        | SOME (false, fst3) => choose n chosen fst3
        | NONE => choose n chosen fst2)
      end
    and choose n chosen fst2 =
      let
        val {cstrs, obls, ...} = #fields fst2;
        (*a pass over the nodes: only at the end, and before a final round or a default*)
        val undecided =
          Lazy.lazy (fn () =>
            (count (#node_looks (#counts env)) (Nodetab.size (#nodes (core_of fst2)));
             open_nodes (#nodes (core_of fst2))));
      in
        if Inttab.is_empty cstrs andalso Inttab.is_empty obls andalso null (Lazy.force undecided)
        then core_of fst2
        else
          (case
            (if by_sweep then sweep_selection env (reference_view (#fields fst2))
             else fast_selection env fst2)
           of
            SOME (sel as {step, selected, ...}) =>
              let
                val _ = trace_round env n sel;
                val fst3 = round env (fast_ops env) chosen sel fst2;
              in
                count (#rounds (#counts env)) 1;
                rounds (n + 1) (fold (fn x => Vartab.update (x, (n, step))) selected chosen) fst3
              end
          | NONE =>
              (case (nodes, Lazy.force undecided) of
                (SOME {final_round, ...}, _ :: _) => rounds n chosen (final_round fst2)
              | _ =>
                  if not (Inttab.is_empty obls) then
                    (*the default of waiting operators: they are functions*)
                    rounds n chosen (edit fst2 (fn m =>
                      Inttab.fold_rev (fn (id, {opT, dom, ran, ...}) => fn () =>
                        (on_core env m [opT, dom, ran] (unify env m (opT, dom --> ran));
                         #owork m := id :: ! (#owork m))) obls ()))
                  else
                    (*C4: no parameter has a typed bound*)
                    rounds n chosen (edit fst2 (fn m =>
                      Inttab.fold_rev (fn (_, {lhs, rhs, ...}) => fn () =>
                        on_core env m [lhs, rhs] (unify env m (lhs, rhs))) cstrs ()))))
      end;
  in rounds end;

(*from round n with the parameters chosen so far*)
fun solve_fast (env: env) nodes (n, chosen, st: state) =
  let
    val result = fast_rounds env nodes n chosen (start env (var_params env st) st);
  in
    (case ! (#smaller_head_set (#counts env)) of
      SOME msg => error msg
    | NONE => result)
  end;



(** preparation: declared types (step 2), types written on variables (step 2b) **)

fun dest_constraint (Const ("_type_constraint_", Type ("fun", [A, _])) $ u) = SOME (A, u)
  | dest_constraint _ = NONE;

(*the type of a position constraint: a parameter, or a function type between two parameters*)
fun is_position_typ A =
  Type_Infer.is_paramT A orelse
    (case A of
      Type ("fun", [A1, A2]) => Type_Infer.is_paramT A1 andalso Type_Infer.is_paramT A2
    | _ => false);

(*the abstraction under constraints with position types, and these constraints, outermost first*)
fun dest_abs_under (t as Abs _) = SOME ([], t)
  | dest_abs_under (t as c $ u) =
      (case dest_constraint t of
        SOME (A, _) =>
          if is_position_typ A then Option.map (apfst (cons c)) (dest_abs_under u) else NONE
      | NONE => NONE)
  | dest_abs_under _ = NONE;

fun strip_param_constraints t =
  (case dest_constraint t of
    SOME (A, u) => if Type_Infer.is_paramT A then strip_param_constraints u else t
  | NONE => t);

fun declared ctxt (Free (x, _)) = is_some (Proof_Context.def_type ctxt (x, ~1))
  | declared ctxt (Var (xi, _)) = is_some (Proof_Context.def_type ctxt xi)
  | declared _ _ = false;

(*step 2b; trial: the forced steps*)
fun written_types (env: env) trial ts st =
  let
    val ctxt = #ctxt env;
    fun add (P as TVar (xi, _)) W = Vartab.map_default (xi, (P, [])) (apsnd (insert (op =) W))
      | add _ _ = I;
    (*bs: the slot of each binder in scope, and whether its binder types it*)
    fun walk bs typed t tab =
      (case t of
        Abs (_, S, b) => walk ((S, typed) :: bs) false b tab
      | _ $ _ =>
          (case dest_constraint t of
            SOME (A, u) =>
              let
                val tab' =
                  if Type_Infer.is_paramT A then tab
                  else
                    (case strip_param_constraints u of
                      v as Free (_, P) => if declared ctxt v then tab else add P A tab
                    | v as Var (_, P) => if declared ctxt v then tab else add P A tab
                    | Bound i =>
                        (case try (nth bs) i of
                          SOME (S, false) => if Type_Infer.is_paramT S then add S A tab else tab
                        | _ => tab)
                    | _ => tab);
                val typed' =
                  if is_position_typ A then typed
                  else (case A of Type ("fun", [A1, _]) => not (Type_Infer.is_paramT A1) | _ => false);
              in walk bs typed' u tab' end
          | NONE => let val (f, u) = Term.dest_comb t in walk bs false u (walk bs false f tab) end)
      | _ => tab);
    val tab = fold (walk [] false) ts Vartab.empty;

    fun fits Wi Wj =
      (count (#written_trials (#counts env)) 1;
        in_trial env trial (map_cs (K [{lhs = Wi, rhs = Wj, origin = (~1, [])}]) st); true)
        handle CLASH (code, msg) => if code = 6 then clash code msg else false;
    fun typ_of (_, (P, Ws)) st =
      (case Ws of
        [W] => unify_eq env (P, W) st
      | _ =>
          let
            val least = filter (fn Wi => forall (fn Wj => Wi = Wj orelse fits Wi Wj) Ws) Ws;
            fun none () =
              clash 0 (fn () =>
                "the types written on a variable have no least one: " ^
                  commas (map (typ_string env (#tye st)) Ws));
          in
            if null least then none ()
            else fold (fn W => unify_eq env (P, W)) least st handle CLASH _ => none ()
          end);
  in Vartab.fold typ_of tab st end;


(** deferred nodes (section 11): what the two inferences share **)

(* recognition *)

(*an application spine: its head, with the constraints around it, and its arguments*)
fun dest_spine t =
  let
    fun dest (t as f $ u) args =
          if is_some (dest_constraint t) then (t, args) else dest f (u :: args)
      | dest t args = (t, args);
  in dest t [] end;

fun strip_head t = (case dest_constraint t of SOME (_, u) => strip_head u | NONE => t);

(*the node at t: the kind whose recognize accepts the head of the spine at t (a constant or a
  schematic variable under its constraints), the head with its constraints, the arguments (any
  number)*)
fun node_of ctxt (kinds: (string * Node_Kinds.node_kind) list) t =
  if null kinds then NONE
  else
    let
      val (h, args) = dest_spine t;
      val h0 = strip_head h;
      fun recognize () =
        Option.map (fn (name, _) => (name, h, args))
          (find_first (fn (_, kind) => #recognize kind ctxt h0) kinds);
    in (case h0 of Const _ => recognize () | Var _ => recognize () | _ => NONE) end;

fun has_node ctxt kinds t =
  not (null kinds) andalso
    (is_some (node_of ctxt kinds t) orelse
      (case t of
        u $ v => has_node ctxt kinds u orelse has_node ctxt kinds v
      | Abs (_, _, b) => has_node ctxt kinds b
      | _ => false));


(* the working batch: a reference stands for a node; a decided node is the application generated
   for its decision, with placeholders for the node's arguments *)

val node_prefix = "_coercion_node_";
fun node_ref i T = Free (node_prefix ^ spell_numbers i, T);
val dest_node_ref = dest_numbers node_prefix;

fun arg_prefix i = "_coercion_arg_" ^ spell_numbers i ^ "_";
fun arg_placeholder i (k, T) = Free (arg_prefix i ^ string_of_int k, T);
fun dest_placeholder i = dest_index (arg_prefix i);

(*the placeholders of the arguments of node i in t replaced by args, t standing m binders below
  the node*)
fun subst_args_below m i args =
  let
    val prefix = arg_prefix i;
    fun subst lev (u as Free (x, _)) =
          (case dest_index prefix x of
            SOME k => Term.incr_boundvars lev (nth args k)
          | NONE => u)
      | subst lev (Abs (x, T, b)) = Abs (x, T, subst (lev + 1) b)
      | subst lev (t $ u) = subst lev t $ subst lev u
      | subst _ u = u;
  in subst m end;

fun subst_args i args = subst_args_below 0 i args;

(*the numbers of the nodes that a walk finds, the prefix followed by their walk order; and the
  numbers given so far*)
fun numbering prefix =
  let val next = Unsynchronized.ref 0 in
    (fn () => (next := ! next + 1; prefix @ [! next - 1]),
     fn () => map (fn k => prefix @ [k]) (0 upto ! next - 1))
  end;


(* reading a decided term *)

(*a type of a decided term or of an answer Refine read by rule 2 of the draft's 4.2: a written
  parameter is read through the table of the preparation, and entered there when it is not in it;
  another schematic type variable (the same one throughout, by schematic), and dummyT, become new
  parameters: a new instance.  olds: the parameters taken from the table*)
fun read_decided_typ (Type ("dummy", [])) (schematic, olds, (tables, idx)) =
      (Type_Infer.mk_param idx [], (schematic, olds, (tables, idx + 1)))
  | read_decided_typ (Type (a, Ts)) acc =
      let val (Us, acc') = fold_map read_decided_typ Ts acc in (Type (a, Us), acc') end
  | read_decided_typ (TVar (xi, S)) (acc as (schematic, olds, st as ({params, ...}: tables, idx))) =
      if Type_Infer.is_param xi then
        (case Vartab.lookup params xi of
          SOME U => (U, (schematic, U :: olds, st))
        | NONE => let val (U, st') = written_param (xi, S) st in (U, (schematic, olds, st')) end)
      else
        (case AList.lookup (op =) schematic xi of
          SOME U => (U, acc)
        | NONE =>
            let val U = Type_Infer.mk_param idx S
            in (U, ((xi, U) :: schematic, olds, (#1 st, idx + 1))) end)
  | read_decided_typ (TFree ("'_dummy_", S)) (schematic, olds, (tables, idx)) =
      (Type_Infer.mk_param idx S, (schematic, olds, (tables, idx + 1)))
  | read_decided_typ T acc = (T, acc);

(*a term at depth d with its loose bound variables written as levels, or with levels written as
  indices: one map does both (11.2)*)
fun flip_levels d =
  let
    fun flip lev (Bound i) = if i >= lev then Bound (2 * lev + d - 1 - i) else Bound i
      | flip lev (Abs (x, T, b)) = Abs (x, T, flip (lev + 1) b)
      | flip lev (t $ u) = flip lev t $ flip lev u
      | flip _ t = t;
  in flip 0 end;

(*the decided term t of a node at depth d, read as text at the node's place (11.2; draft 4.2 rules 1
  to 4): its levels become indices; a written parameter is read through the table of the
  preparation, and entered there when it is not in it; another schematic type variable, and dummyT,
  become new parameters; a constant gets a new instance of its declared type, equated with the type
  written on it; a free or schematic variable is the batch's, and one the batch does not have is
  entered in the table, under the constraint of its declared type.  head: whether a schematic
  variable heads nodes (its parameter is no variable's).  Result: the term, the equations, the
  parameters of the batch it reads, the types of its new variables; the tables and the index*)
fun read_decided ctxt head d t (tables, idx) =
  let
    val state = Unsynchronized.ref (tables: tables, idx: int);
    val eqs = Unsynchronized.ref ([]: (typ * typ) list);
    val olds = Unsynchronized.ref ([]: typ list);
    val news = Unsynchronized.ref ([]: typ list);
    val schematic = Unsynchronized.ref ([]: (indexname * typ) list);
    fun new S =
      let val (tabs, i) = ! state in state := (tabs, i + 1); Type_Infer.mk_param i S end;
    fun equate (T, U) = Unsynchronized.change eqs (cons (T, U));
    fun typ T =
      let val (U, (schematic', olds', st')) = read_decided_typ T (! schematic, ! olds, ! state)
      in schematic := schematic'; olds := olds'; state := st'; U end;
    fun instance T = Term.typ_subst_TVars (map (fn (xi, S) => (xi, new S)) (Term.add_tvarsT T [])) T;
    fun variable mk xi T =
      let
        val ({params, vars}, i) = ! state;
        val (P, entered) =
          (case Vartab.lookup vars xi of
            SOME P => (Unsynchronized.change olds (cons P); (P, false))
          | NONE =>
              let val P = Type_Infer.mk_param i []
              in state := ({params = params, vars = Vartab.update (xi, P) vars}, i + 1); (P, true) end);
        val v = mk P;
        val _ = if T = dummyT then () else equate (P, typ T);
        val _ = if entered andalso not (head v) then Unsynchronized.change news (cons P) else ();
      in
        (case (entered, Proof_Context.def_type ctxt xi) of
          (true, SOME D) =>
            let val (D', st') = read_written D (! state) in state := st'; Type.constraint D' v end
        | _ => v)
      end;
    fun term lev (Const ("_type_constraint_", T) $ u) =
          let val A = typ (domain_type T) in Const ("_type_constraint_", A --> A) $ term lev u end
      | term _ (Const (c, T)) =
          (case Type_Infer_Context.const_type ctxt c of
            SOME D =>
              let val D' = instance D
              in if T = dummyT then () else equate (D', typ T); Const (c, D') end
          | NONE => error ("Undeclared constant: " ^ quote c))
      | term _ (Free (x, T)) = variable (fn P => Free (x, P)) (x, ~1) T
      | term _ (Var (xi, T)) =
          (case Proof_Context.def_type ctxt xi of
            SOME (Type ("_polymorphic_", [U])) => Var (xi, instance U)
          | _ => variable (fn P => Var (xi, P)) xi T)
      | term lev (Bound i) = if i >= lev then Bound (2 * lev + d - 1 - i) else Bound i
      | term lev (Abs (x, T, b)) = Abs (x, typ T, term (lev + 1) b)
      | term lev (f $ u) = term lev f $ term lev u;
    val t' = term 0 t;
  in ((t', rev (! eqs), ! olds, rev (! news)), ! state) end;

(*the type slots of the abstractions of a term*)
fun slots (Abs (_, T, b)) = cons T #> slots b
  | slots (t $ u) = slots t #> slots u
  | slots _ = I;


(* the nodes of a decision *)

(*a new node whose head is a schematic variable joins the nodes of that head*)
fun add_var_head i (Var (xi, _)) = Vartab.map_default (xi, ([], NONE)) (apfst (fn is => is @ [i]))
  | add_var_head _ _ = I;

(*the decision of the schematic-variable head of a node, once it has one (11.4)*)
fun head_decision (var_heads: var_heads) ({head, ...}: node_entry) =
  (case head of
    Var (xi, _) => Option.mapPartial #2 (Vartab.lookup var_heads xi)
  | _ => NONE);

(*after the decision of node i on t: the other undecided nodes of its schematic-variable head, if
  this is the head's first decision, with the decision recorded*)
fun head_decided i t (var_heads: var_heads) (nodes: nodes) =
  (case #head (#1 (the (Nodetab.lookup nodes i))) of
    Var (xi, _) =>
      (case Vartab.lookup var_heads xi of
        SOME (is, NONE) =>
          (filter (fn j => j <> i andalso
              (case Nodetab.lookup nodes j of SOME (_, Open _) => true | _ => false)) is,
           Vartab.update (xi, (is, SOME t)) var_heads)
      | _ => ([], var_heads))
  | _ => ([], var_heads));

(*the nodes found in the decided term of node i (draft 4.2 rule 6): in the arguments of each, the
  placeholders of i's arguments are replaced by these arguments, raised over the binders of the term
  between, and the nodes in such an argument whose parent is i take the found node as theirs*)
fun place_arguments i found (nodes: nodes) =
  let
    val ({args, binders, ...}, _) = the (Nodetab.lookup nodes i);
    fun refs t =
      Term.fold_aterms (fn Free (x, _) => (case dest_node_ref x of SOME c => cons c | NONE => I)
        | _ => I) t [];
    fun place j nodes =
      let
        val ({args = args_j, binders = binders_j, ...}, _) = the (Nodetab.lookup nodes j);
        val ks =
          fold (Term.fold_aterms (fn Free (x, _) =>
              (case dest_placeholder i x of SOME k => insert (op =) k | NONE => I)
            | _ => I)) args_j [];
        val subst = subst_args_below (length binders_j - length binders) i args;
        fun reparent c = Nodetab.map_entry c (apfst (map_node_entry I (K (SOME j))));
      in
        if null ks then nodes
        else
          nodes
          |> Nodetab.map_entry j (apfst (map_node_entry (fn (spine, us) => (subst spine, map subst us)) I))
          |> fold reparent (maps (refs o nth args) ks)
      end;
  in fold place found nodes end;


(* writing the batch out *)

(*the closed coercion co applied to u: a redex this creates when u is an abstraction is
  contracted, and the abstraction keeps the bound names of u*)
fun apply_coercion co u =
  (case co of
    Abs (_, _, body) =>
      let
        fun subst lev t =
          (case Term.strip_comb t of
            (Bound i, args) =>
              if i = lev then Term.betapplys (Term.incr_boundvars lev u, map (subst lev) args)
              else Term.list_comb (Bound (if i > lev then i - 1 else i), map (subst lev) args)
          | (Abs (x, T, b), args) =>
              Term.list_comb (Abs (x, T, subst (lev + 1) b), map (subst lev) args)
          | (f, args) => Term.list_comb (f, map (subst lev) args));
        fun rename (Abs (_, T, b)) (Abs (y, _, b')) = Abs (y, T, rename b b')
          | rename t _ = t;
      in rename (subst 0 body) u end
  | _ => co $ u);

(*the batch, its constraints kept or not; a marker becomes the coercion that build gives for it
  (none: the identity), or nothing without build; a reference becomes its node: an undecided one,
  or a decided one i that kept holds for, with head h and arguments args as node i h args; any other
  decided one written out with its arguments in place (E(C))*)
fun write_batch_by constraints (nodes: nodes) build kept node =
  let
    fun write (Const ("_type_constraint_", T) $ t) =
          if constraints then Const ("_type_constraint_", T) $ write t else write t
      | write (t as Free (x, Type ("fun", [S, T])) $ u) =
          (case dest_marker x of
            SOME m =>
              (case Option.mapPartial (fn b => b (m, S, T)) build of
                NONE => write u
              | SOME co => apply_coercion co (write u))
          | NONE => (case t of f $ _ => write f $ write u | _ => t))
      | write (t $ u) = write t $ write u
      | write (Abs (x, T, b)) = Abs (x, T, write b)
      | write (t as Free (x, _)) =
          (case dest_node_ref x of
            NONE => t
          | SOME i =>
              (case the (Nodetab.lookup nodes i) of
                ({args, spine, ...}, Done (_, app)) =>
                  if kept i then as_node i spine
                  else write (subst_args i args app)
              | ({spine, ...}, Open _) => as_node i spine))
      | write t = t
    and as_node i spine = uncurry (node i) (Term.strip_comb (write spine));
  in map write end;

val write_batch = write_batch_by false;


(* what a kind is given (11.2) *)

val rigid = not o Type_Infer.is_param;

fun norm_term tye = Term.map_types (norm_typ tye);

(*the arguments of node i as in E(C): no coercion, no marker, an inner undecided node as a node,
  a bound variable of the surrounding text as its level; the types read are counted*)
fun node_args (counts: counts) tye (nodes: nodes) i =
  let val ({args, binders, ...}, _) = the (Nodetab.lookup nodes i) in
    map (flip_levels (length binders) o norm_term tye)
      (write_batch nodes NONE (K false) (K (curry Term.list_comb))
        args)
    |> tap (fn ts =>
      count (#type_nodes counts) (fold (fold_types (Integer.add o Term.size_of_typ)) ts 0))
  end;

(*the view of node i; its inst reads through the tables and the index in reader, which it may
  extend*)
fun node_view counts tye (nodes: nodes) reader i : Node_Kinds.node =
  let
    val ({head, headT, ...}, _) = the (Nodetab.lookup nodes i);
    fun inst T =
      let
        val (U, st') = read_written T (! reader);
        val A = norm_typ tye U;
      in reader := st'; count (#type_nodes counts) (Term.size_of_typ A); A end;
  in
    {head = norm_term tye head, typ = norm_typ tye headT,
     args = fn () => node_args counts tye nodes i, inst = inst}
  end;

(*the same view, its calls of inst recorded in reads, the latest first*)
fun recording reads ({head, typ, args, inst}: Node_Kinds.node) : Node_Kinds.node =
  {head = head, typ = typ, args = args,
   inst = fn T => let val A = inst T in Unsynchronized.change reads (cons (T, A)); A end};

(*a call of examine of the kind of node i (11.2), with the types inst read and their answers*)
fun examine_node ctxt kinds (counts: counts) tye (nodes: nodes) reader i =
  let val reads = Unsynchronized.ref [] in
    count (#examinations counts) 1;
    (#examine (the (AList.lookup (op =) kinds (#kind (#1 (the (Nodetab.lookup nodes i))))))
      ctxt {rigid = rigid} (recording reads (node_view counts tye nodes reader i)),
     rev (! reads))
  end;

(*batch () for a call of examine_final on the nodes ids (all undecided nodes of its kind in a final
  round, all its decided ones at the last check): they stay nodes; the head of any other undecided
  node becomes a free variable named after its number, new to the batch and the context*)
fun kind_batch ctxt tye (nodes: nodes) build ts ids =
  let
    val asked = Nodetab.defined (fold Nodetab.insert_set ids Nodetab.empty);
    val used = fold Term.declare_free_names ts (Variable.names_of ctxt);
    fun node i h args =
      if asked i then Term.list_comb (h, args)
      else
        Term.list_comb
          (Free (#1 (Name.variant ("node" ^ spell_numbers i) used), fastype_of h), args);
  in #2 (Type_Infer.finish ctxt tye ([], write_batch nodes build asked node ts)) end;

(*examine_final of a kind on its nodes ids, through the memo (11.5): a remembered answer is taken
  when the key of the remembered call is the key of this one, formed from what that call read*)
fun examine_final ctxt (memo: memo_entry list Unsynchronized.ref) counts tye nodes reader batch
    (name, kind: Node_Kinds.node_kind) ids =
  let
    val views = map (node_view counts tye nodes reader) ids;
    val args = map (fn {args, ...}: Node_Kinds.node => Lazy.lazy args) views;
    val the_batch = Lazy.lazy batch;
    fun key used answers =
      Type_Infer.finish ctxt tye
        (map #typ views @ flat answers, map #head views @ maps (Lazy.force o nth args) used);
    fun remembered ({kind, size, used, asked, key = k, batch, ...}: memo_entry) =
      kind = name andalso size = length ids andalso
        key used (map2 (fn {inst, ...}: Node_Kinds.node => map inst) views asked) = k andalso
        (case batch of NONE => true | SOME b => b = Lazy.force the_batch);
  in
    (case find_first remembered (! memo) of
      SOME {answers, ...} => answers
    | NONE =>
        let
          val used = Unsynchronized.ref ([]: int list);
          val read_batch = Unsynchronized.ref false;
          val reads = map (K (Unsynchronized.ref [])) ids;
          val views' =
            views |> map_index (fn (k, view) =>
              let val {head, typ, inst, ...} = recording (nth reads k) view in
                {head = head, typ = typ, inst = inst,
                 args = fn () =>
                  (Unsynchronized.change used (insert (op =) k); Lazy.force (nth args k))}
              end);
          val answers =
            #examine_final kind ctxt
              {rigid = rigid, batch = fn () => (read_batch := true; Lazy.force the_batch)} views';
          val used' = sort int_ord (! used);
          val reads' = map (rev o !) reads;
        in
          Unsynchronized.change memo (cons
            {kind = name, size = length ids, used = used', asked = map (map #1) reads',
             key = key used' (map (map #2) reads'),
             batch = if ! read_batch then SOME (Lazy.force the_batch) else NONE,
             answers = answers});
          answers
        end)
  end;

(*the kinds of the nodes ids, each with its nodes, in the order of its first node*)
fun by_kind kinds (nodes: nodes) ids =
  let
    fun kind_of i = #kind (#1 (the (Nodetab.lookup nodes i)));
    fun group name =
      ((name, the (AList.lookup (op =) kinds name)), filter (fn i => kind_of i = name) ids);
  in map group (distinct (op =) (map kind_of ids)) end;

(*a final round on the undecided nodes ids (11.5) on the state the kinds see (tye, nodes, reader,
  batch for the nodes asked about): its Decide answers are applied to st by apply, which raises
  CLASH at a conflict; without one, the nodes are not decided (reporting: the kinds' report gives
  the text of the error)*)
fun final_round_by ctxt kinds memo counts reporting tye nodes reader batch apply ids st =
  let
    val calls = by_kind kinds nodes ids;
    val answers =
      calls |> maps (fn (kind, ids') =>
        ids' ~~ examine_final ctxt memo counts tye nodes reader (batch ids') kind ids');
    val decides =
      map_filter (fn (i, Node_Kinds.Decide t) => SOME (i, t) | _ => NONE) answers;
  in
    if not (null decides) then
      (apply decides st
        handle CLASH (6, msg) => clash 6 msg
          | CLASH _ => clash 7 (K "the decisions of a final round on deferred nodes conflict"))
    else
      (if reporting then
        calls |> List.app (fn ((_, kind), ids') =>
          #report kind ctxt Node_Kinds.Undecided (map (node_view counts tye nodes reader) ids'))
       else ();
       clash 7 (K "deferred nodes are not decided"))
  end;


(* coercion permissions (7.3) *)

(*the permission at the operand of the operator t, where the permission is old: what the
  coercion_args entry of t's head gives for this operand*)
fun update_coerce_arg (data: data) old t =
  let
    val coerce_args = the_default [] o Symtab.lookup (#coerce_args data);
    fun update _ [] = old
      | update 0 (coerce :: _) = (case coerce of LEAVE => old | PERMIT => true | FORBID => false)
      | update n (_ :: cs) = update (n - 1) cs;
    val (f, n) = Term.strip_comb (Type.strip_constraints t) ||> length;
  in update n (case f of Const (name, _) => coerce_args name | _ => []) end;

(*draft 4.2 rule 5, wherever a decision of node i is applied (stage 0, the attempt of 7.1, the
  solver): the free variable x, reached where the permission is c, is an argument of node i, whose
  permission is coerce*)
fun check_permission i coerce c x =
  if c <> coerce andalso is_some (dest_placeholder i x) then
    clash 7 (K "a decision puts an argument of its deferred node where coercions are permitted \
      \otherwise")
  else ();


(* the inference that handles nodes (11.3): the walk of plain type inference; a node is examined
   when its arguments are walked, and again when it is marked or a parameter it waits on is bound;
   final rounds follow the walk *)

(*reporting: the kinds' report gives the text of an error (else the inference fails with CLASH
  only: the attempt of 7.1); tables0: the tables of the preparation.  Result: the substitution, the
  batch written out, the decided terms by number*)
fun infer_nodes ctxt kinds memo (counts as {node_looks, final_rounds = rounds, ...}: counts)
    reporting tables0 (ts, idx) =
  let
    val data = #1 (Data.get (Context.Proof ctxt));
    val tye_idx = Unsynchronized.ref (Vartab.empty, idx);
    val tables = Unsynchronized.ref (tables0: tables);
    val nodes = Unsynchronized.ref (Nodetab.empty: nodes);
    val var_heads = Unsynchronized.ref (Vartab.empty: var_heads);
    (*the waiting index: a parameter, the undecided nodes that wait on it*)
    val waiting = Unsynchronized.ref (Vartab.empty: Nodetab.set Vartab.table);
    (*the nodes to look at: entered, marked, or a parameter they wait on bound*)
    val due = Unsynchronized.ref Nodetab.empty;
    (*while a decided application is walked, nothing is looked at: its nodes have their arguments
      only after the walk*)
    val walking_decision = Unsynchronized.ref 0;
    val _ = audit_start ctxt (if reporting then "stage 0" else "attempt") (fn () => ! nodes) [];
    fun tye () = #1 (! tye_idx);
    fun fresh S () =
      let val (tye, idx) = ! tye_idx
      in tye_idx := (tye, idx + 1); (Type_Infer.mk_param idx S, ()) end;
    fun look i = Unsynchronized.change due (Nodetab.insert_set i);
    (*f on the tables and the index of the parameters*)
    fun on_tables f =
      let
        val (tye, idx) = ! tye_idx;
        val (x, (tables', idx')) = f (! tables, idx);
      in tables := tables'; tye_idx := (tye, idx'); x end;
    fun head v = is_some (node_of ctxt kinds v);
    (*a parameter that the unification binds occurs in T or U as they read before it*)
    fun unify (T, U) =
      let
        val candidates =
          if Vartab.is_empty (! waiting) then []
          else Term.add_tvarsT (norm_typ (tye ()) (T --> U)) [];
      in
        Unsynchronized.change tye_idx (strong_unify ctxt (T, U))
          handle NO_UNIFIER msg => clash 0 msg;
        candidates |> List.app (fn (xi, _) =>
          (case Vartab.lookup (! waiting) xi of
            SOME ids =>
              if Vartab.defined (tye ()) xi then
                (Unsynchronized.change waiting (Vartab.delete xi);
                 Nodetab.fold (fn (i, ()) => fn () => look i) ids ())
              else ()
          | NONE => ()))
      end;
    fun node_at i = the (Nodetab.lookup (! nodes) i);
    fun set_status i status =
      Unsynchronized.change nodes (Nodetab.map_entry i (apsnd (K status)));

    (*Decide: t read at the node's place, and the decided application walked (11.3, 11.4); then
      the other nodes of its schematic-variable head, and the nodes found in it whose head has a
      decision, are decided*)
    fun decide i t =
      (case node_at i of
        ({argTs, result, binders, coerce, ...}, Open _) =>
          let
            val _ = audit_tried ctxt (i, t);
            val (t', eqs, _, _) = on_tables (read_decided ctxt head (length binders) t);
            val _ = List.app unify eqs;
            val (number, numbered) = numbering i;
            val _ = walking_decision := ! walking_decision + 1;
            val (app, U) =
              walk number (check_permission i coerce) true coerce binders (SOME i)
                (Term.betapplys (t', map_index (arg_placeholder i) argTs));
            val found = numbered ();
            val _ = Unsynchronized.change nodes (place_arguments i found);
            val _ = set_status i (Done (t, app));
            val _ = walking_decision := ! walking_decision - 1;
            val _ = unify (U, result);
            val (marked, nodes') = mark_parent (count node_looks) i (! nodes);
            val _ = nodes := nodes';
            val _ = Option.app look marked;
            val (others, var_heads') = head_decided i t (! var_heads) (! nodes);
            val _ = var_heads := var_heads';
          in
            List.app (fn j => decide j t) others;
            found |> List.app (fn j =>
              Option.app (decide j) (head_decision (! var_heads) (#1 (node_at j))))
          end
      | _ => ())
    and refine i U =
      let
        val U' =
          on_tables (fn st =>
            let val (U', (_, _, st')) = read_decided_typ U ([], [], st) in (U', st') end);
      in unify (U', #headT (#1 (the (Nodetab.lookup (! nodes) i)))) end

    (*a node left undecided waits on the parameters of its stamp; before its Refine is applied, so
      that a Refine that changes the type has it looked at again*)
    and examine i =
      let
        val reader = Unsynchronized.ref (! tables, #2 (! tye_idx));
        val (decision, reads) = examine_node ctxt kinds counts (tye ()) (! nodes) reader i;
        val _ = on_tables (K ((), ! reader));
        val T = norm_typ (tye ()) (#headT (#1 (node_at i)));
        fun wait () =
          Unsynchronized.change waiting
            (fold (fn (xi, _) =>
                if Type_Infer.is_param xi
                then Vartab.map_default (xi, Nodetab.empty) (Nodetab.insert_set i) else I)
              (fold Term.add_tvarsT (T :: map #2 reads) []));
      in
        set_status i (Open (SOME (T, reads), false));
        (case decision of
          Node_Kinds.Decide t => decide i t
        | Node_Kinds.Refine U => (wait (); refine i U)
        | Node_Kinds.Wait => wait ())
      end

    (*the nodes looked at, least number first; each is examined when it is due again (11.4)*)
    and settle () =
      if ! walking_decision > 0 then ()
      else
        (case Nodetab.min (! due) of
          NONE => ()
        | SOME (i, ()) =>
            (Unsynchronized.change due (Nodetab.delete i);
             count node_looks 1;
             if due_again (! tables) (tye ()) (node_at i) then examine i else ();
             settle ()))

    (*coerce: the permission of 7.3 where t stands, as the generation computes it; at_free c x: a
      free variable x is reached where the permission is c*)
    and walk number at_free detect coerce bs parent t =
      (case if detect then node_of ctxt kinds t else NONE of
        SOME (kind, h, args) => walk_node number at_free coerce bs parent kind h args
      | NONE =>
          (case t of
            Const (_, T) => (t, T)
          | Free (x, T) => (at_free coerce x; (t, T))
          | Var (_, T) => (t, T)
          | Bound i =>
              (t, nth bs i handle General.Subscript =>
                error ("Loose bound variable: B." ^ string_of_int i))
          | Abs (x, T, b) =>
              let val (b', U) = walk number at_free detect coerce (T :: bs) parent b
              in (Abs (x, T, b'), T --> U) end
          | f $ u =>
              let
                val (f', T) = walk number at_free detect coerce bs parent f;
                val (u', U) =
                  walk number at_free detect (update_coerce_arg data coerce f) bs parent u;
                val (V, ()) = fresh [] ();
              in unify (U --> V, T); settle (); (f' $ u', V) end))
    (*inside the arguments of a node its own permission holds (11.4)*)
    and walk_node number at_free coerce bs parent kind h args =
      let
        val i = number ();
        val (h', T) = walk number at_free false coerce bs parent h;
        fun arg a (args', argTs, F) =
          let
            val (a', A) = walk number at_free true coerce bs (SOME i) a;
            val (V, ()) = fresh [] ();
          in unify (A --> V, F); settle (); (a' :: args', A :: argTs, V) end;
        val (args', argTs, R) = fold arg args ([], [], T);
        val entry =
          {kind = kind, head = strip_head h, spine = Term.list_comb (h', rev args'),
           args = rev args', argTs = rev argTs, headT = T, doms = rev argTs, result = R,
           binders = bs, parent = parent, coerce = coerce};
      in
        Unsynchronized.change nodes (Nodetab.update (i, (entry, Open (NONE, false))));
        Unsynchronized.change var_heads (add_var_head i (strip_head h));
        look i;
        settle ();
        (node_ref i R, R)
      end;
    val (number, _) = numbering [];
    val ts' = map (#1 o walk number (K (K ())) true true [] NONE) ts;

    (*on the current substitution: plain type inference has no choice step*)
    fun final_rounds () =
      (count node_looks (Nodetab.size (! nodes));
       (case open_nodes (! nodes) of
         [] => ()
       | ids =>
          let val reader = Unsynchronized.ref (! tables, #2 (! tye_idx)) in
            count rounds 1;
            final_round_by ctxt kinds memo counts reporting (tye ()) (! nodes) reader
              (fn ids' => fn () => kind_batch ctxt (tye ()) (! nodes) NONE ts' ids')
              (fn decides => fn () =>
                (on_tables (K ((), ! reader)); List.app (uncurry decide) decides)) ids ();
            settle ();
            final_rounds ()
          end));
    val _ = final_rounds ();
  in
    (tye (), write_batch (! nodes) NONE (K false) (fn _ => raise Fail "infer_nodes") ts',
     decisions (! nodes))
  end;


(** generation of constraints **)


(*the term with its insertion points marked, and its type, under the binders bs and below the node
  parent; coerce: coercions are permitted at the top.  detect: a deferred node is recorded, under
  the number that number gives, and a reference to it stands for it (11.4).  at_free c x: a free
  variable x is reached where the permission is c*)
fun generate_by (env: env) detect number at_free coerce bs parent =
  let
    (*a term of type T where U is expected*)
    fun expect coerce (T, U) t st =
      if coerce then insertion_point (T, U) t st else (t, unify_eq env (T, U) st);

    fun gen bs coerce parent t st =
      (case if detect then node_of (#ctxt env) (#kinds env) t else NONE of
        SOME (kind, h, args) => node bs coerce parent kind h args st
      | NONE => gen' bs coerce parent t st)

    and gen' _ _ _ (t as Const (_, T)) st = (t, T, st)
      | gen' _ coerce _ (t as Free (x, T)) st = (at_free coerce x; (t, T, st))
      | gen' _ _ _ (t as Var (_, T)) st = (t, T, st)
      | gen' bs _ _ (t as Bound i) st =
          (t, nth bs i handle General.Subscript =>
            error ("Loose bound variable: B." ^ string_of_int i), st)
      | gen' bs coerce parent (Abs (x, S, b)) st =
          let val (b', B, st') = gen (S :: bs) coerce parent b st
          in (Abs (x, S, b'), S --> B, st') end
      | gen' bs coerce parent (t as c $ u) st =
          (case dest_constraint t of
            SOME (A, _) =>
              (*step 2: the constraint directly around a declared variable is its type*)
              if declared (#ctxt env) u then equation bs coerce parent c A u st
              else if Type_Infer.is_paramT A then equation bs coerce parent c A u st
              else
                (case (A, dest_abs_under u) of
                  (Type ("fun", [A1, A2]), SOME (cs, Abs (x, S, b))) =>
                    if is_position_typ A then equation bs coerce parent c A u st
                    else
                      (*the binder rule*)
                      let
                        val (b', B, st1) = gen (S :: bs) coerce parent b (unify_eq env (S, A1) st);
                        val (b'', st2) =
                          if Type_Infer.is_paramT A2 then (b', unify_eq env (B, A2) st1)
                          else expect coerce (B, A2) b' st1;
                        val st3 =
                          fold (fn Const (_, Type ("fun", [P, _])) => unify_eq env (P, A)
                            | _ => I) cs st2;
                      in (c $ fold_rev (fn c' => fn t' => c' $ t') cs (Abs (x, S, b'')), A, st3) end
                | _ =>
                    let
                      val (u', U, st1) = gen bs coerce parent u st;
                      val (u'', st2) = expect coerce (U, A) u' st1;
                    in (c $ u'', A, st2) end)
          | NONE => application bs coerce parent c u st)

    and equation bs coerce parent c A u st =
      let val (u', U, st') = gen bs coerce parent u st
      in (c $ u', A, unify_eq env (U, A) st') end

    and application bs coerce parent t u st =
      let val (t', T, st1) = gen bs coerce parent t st
      in #1 (operand bs coerce false parent (t, t', T) u st1) end

    (*the application of the operator t (generated t', of type T) to u: the application, its
      type, the state; and the operand as generated (without its own insertion point), its type,
      the type it is expected at.  of_node: u is an argument of a node, whose head's entry governs
      u itself only; inside u the node's own permission holds, as in E(C) (11.4)*)
    and operand bs coerce of_node parent (t, t', T) u st1 =
      let
        val coerce' = update_coerce_arg (#data env) coerce t;
        val (u', U, st2) = gen bs (if of_node then coerce else coerce') parent u st1;
        val (d, st3) = fresh_walk [] st2;
        val (r, st4) = fresh_walk [] st3;
        val (t'', st5) =
          if not (#fun_edges env) then (t', unify_eq env (T, d --> r) st4)
          else
            (case Type_Infer.deref (#tye st4) T of
              Type ("fun", _) => (t', unify_eq env (T, d --> r) st4)
            | TVar (xi, _) =>
                if Type_Infer.is_param xi then
                  (*the obligation waits; its insertion point is kept for F7*)
                  let val i = #markers st4 in
                    (Free (marker_name i, T --> d --> r) $ t',
                      st4 |> map_obls (cons {opT = T, dom = d, ran = r, marker = i})
                      |> map_markers (Integer.add 1))
                  end
                else (t', unify_eq env (T, d --> r) st4)
            | Type (a, _) =>
                if le_head env (a, "fun")
                then insertion_point (T, d --> r) t' st4
                else clash 1 (K "operator not of function type")
            | _ => (t', unify_eq env (T, d --> r) st4));
        val (u'', st6) = expect coerce' (U, d) u' st5;
      in ((t'' $ u'', r, st6), (u', U, d)) end

    (*a node: its head is generated as a leaf, its arguments as the operands of its applications*)
    and node bs coerce parent kind h args st =
      let
        val i = number ();
        val (h', T, st1) = generate_by env false number at_free coerce bs parent h st;
        fun arg a ((t, t', T), args', argTs, doms, st) =
          let val ((t'', r, st'), (a', A, d)) = operand bs coerce true (SOME i) (t, t', T) a st
          in ((t $ a, t'', r), a' :: args', A :: argTs, d :: doms, st') end;
        val ((_, spine, R), args', argTs, doms, st2) = fold arg args ((h, h', T), [], [], [], st1);
        val entry =
          {kind = kind, head = strip_head h, spine = spine, args = rev args', argTs = rev argTs,
           headT = T, doms = rev doms, result = R, binders = bs, parent = parent,
           coerce = coerce};
      in
        (node_ref i R, R,
          st2 |> map_nodes (Nodetab.update (i, (entry, Open (NONE, false))))
          |> map_var_heads (add_var_head i (strip_head h)))
      end;
  in gen bs coerce parent end;

(*the batch: the nodes it has are numbered by walk order*)
fun generate env number = generate_by env true number (K (K ())) true [] NONE;


(** deferred nodes in the two solvers (11.4 to 11.6) **)

(*what the application of a decision did: the nodes it decided, those it found, the types whose
  parameters it may have assigned, and those it made variables' types*)
type applied = {decided: int list list, found: int list list, types: typ list, variables: typ list};

fun join_applied (a: applied) (b: applied) : applied =
  {decided = #decided a @ #decided b, found = #found a @ #found b, types = #types a @ #types b,
   variables = #variables a @ #variables b};

(*Decide t (11.4): t read at the node's place (read_decided), and the application of it to the
  node's arguments generates at the node's place what it would in E(C); at each argument the
  permission is compared with the node's (draft 4.2 rule 5).  The node's own operand constraints
  stay, without their insertion points.  Then the other undecided nodes of its schematic-variable
  head, and the nodes found in it whose head has a decision, are decided*)
fun decide_node (env: env) i t (st: state) : state * applied =
  let
    val {argTs, result, coerce, binders, ...} = node_entry st i;
    val head = is_some o node_of (#ctxt env) (#kinds env);
    val ((t', eqs, olds, news), st1) =
      let val (read, (tables, idx)) = read_decided (#ctxt env) head (length binders) t (#tables st, #idx st)
      in (read, map_tables_idx (K (tables, idx)) st) end;
    val app = Term.betapplys (t', map_index (arg_placeholder i) argTs);
    val (number, numbered) = numbering i;
    val (app', U, st2) =
      generate_by env true number (check_permission i coerce) coerce binders (SOME i) app
        (fold (unify_eq env) eqs st1);
    val found = numbered ();
    val variables = news @ slots app [];
    val st3 =
      unify_eq env (U, result) st2
      |> map_nodes (place_arguments i found #> Nodetab.map_entry i (apsnd (K (Done (t, app'))))
        #> (#2 o mark_parent (count (#node_looks (#counts env))) i))
      |> map_var_types (append variables);
    val (others, var_heads) = head_decided i t (#var_heads st3) (#nodes st3);
    val st4 = map_var_heads (K var_heads) st3;
    val at_once =
      map_filter (fn j => Option.map (pair j) (head_decision var_heads (node_entry st4 j))) found;
    fun again (j, t_j) (st, a) =
      (case Nodetab.lookup (#nodes st) j of
        SOME (_, Open _) => decide_node env j t_j st ||> join_applied a
      | _ => (st, a));
  in
    fold again (map (rpair t) others @ at_once)
      (st4,
       {decided = [i], found = found,
        types = result :: argTs @ (if Term.is_open t then binders else []) @ olds,
        variables = variables})
  end;

(*Refine U (11.4): U read by rule 2 (read_decided_typ), a new instance, unified into T, the new
  instance first: a T that is already an instance of U does not change.  Result: the state, and
  the parameters U took from the table*)
fun refine_node (env: env) i U (st: state) =
  let val (U', (_, olds, tables_idx)) = read_decided_typ U ([], [], (#tables st, #idx st))
  in (unify_eq env (U', #headT (node_entry st i)) (map_tables_idx (K tables_idx) st), olds) end;

(*the operations on the state of either solver that the nodes need*)
type 'st node_ops =
 {core: 'st -> state,  (*its substitution and nodes*)
  map_nodes: (nodes -> nodes) -> 'st -> 'st,
  stamp: (int list * stamp) list -> tables * int -> 'st -> 'st,  (*an examination: its stamps,
    and the tables and the index after its calls of inst*)
  decide: int list -> term -> 'st -> 'st,
  refine: int list -> typ -> 'st -> 'st,
  forced: 'st -> 'st};

(*the stamps of an examination, and the tables and the index its calls of inst left*)
fun stamp_nodes stamps tables_idx =
  map_nodes (fold (fn (i, s) => Nodetab.map_entry i (apsnd (K (Open (SOME s, false))))) stamps)
  #> map_tables_idx (K tables_idx);

fun reference_node_ops (env: env) : state node_ops =
 {core = I, map_nodes = map_nodes, stamp = stamp_nodes, decide = fn i => #1 oo decide_node env i,
  refine = fn i => #1 oo refine_node env i, forced = forced env};

(*node i leaves the undecided nodes of the incremental state: decided, or dropped from a copy*)
fun close_node (m: machine) i =
  #log m := Node_Closed (i, index_types (the (Nodetab.lookup (#nodes (! (#core m))) i))) ::
    ! (#log m);

(*the incremental solver: every operation goes through its machine, so that the occurrence index,
  the worklists, the order and the log see it*)
fun fast_node_ops (env: env) : fstate node_ops =
 {core = core_of,
  map_nodes = fn f => fn fst => edit fst (fn m => on_core env m [] (map_nodes f)),
  stamp = fn stamps => fn tables_idx => fn fst => edit fst (fn m =>
    let
      val nodes = #nodes (! (#core m));
      (*a node whose stamps have read types moves in the index of the nodes*)
      val moved =
        map_filter (fn (i, (_, reads)) =>
          (case Nodetab.lookup nodes i of
            SOME (node as (_, Open (stamp, _))) =>
              if null reads andalso (case stamp of SOME (_, []) => true | NONE => true | _ => false)
              then NONE
              else SOME (i, index_types node)
          | _ => NONE)) stamps;
    in
      on_core env m [] (stamp_nodes stamps tables_idx);
      #log m := fold (cons o Node_Stamped) moved (! (#log m))
    end),
  decide = fn i => fn t => fn fst => edit fst (fn m =>
    let
      val nodes = #nodes (! (#core m));
      val applied = Unsynchronized.ref NONE;
      val _ =
        on_core_with env m (fn core =>
          let val (core', a) = decide_node env i t core
          in applied := SOME a; (core', #types a) end);
      val {decided, found, variables, ...} = the (! applied);
      val nodes' = #nodes (! (#core m));
      fun log w = #log m := w :: ! (#log m);
    in
      decided |> List.app (fn j =>
        Option.app (fn node => log (Node_Closed (j, index_types node))) (Nodetab.lookup nodes j));
      found |> List.app (fn j =>
        (case Nodetab.lookup nodes' j of SOME (_, Open _) => log (Node_Added j) | _ => ()));
      if null variables then () else log (Variables_Added variables)
    end),
  refine = fn i => fn U => fn fst => edit fst (fn m =>
    on_core_with env m (fn core =>
      let val (core', olds) = refine_node env i U core
      in (core', #headT (node_entry core i) :: olds) end)),
  forced = forced_fast env};

(*Decide t applied to node i, for the audit too*)
fun audited_decide (env: env) (ops: 'st node_ops) i t st =
  let
    val _ = audit_tried (#ctxt env) (i, t);
    val st' = #decide ops i t st;
  in audit_state (#ctxt env) (#core ops st'); st' end;

(*the examination of the nodes ids at a fixpoint (11.4): each is stamped with its type and what inst
  read, and the Decide and Refine answers are applied together, each to a node that is still
  undecided; true: one was applied*)
fun examine_nodes (env: env) (ops: 'st node_ops) ids st =
  if null ids then (false, st)
  else
    let
      val {tye, nodes, tables, idx, ...} = #core ops st;
      val reader = Unsynchronized.ref (tables, idx);
      val answers =
        map (fn i => (i, examine_node (#ctxt env) (#kinds env) (#counts env) tye nodes reader i))
          ids;
      val stamps =
        map (fn (i, (_, reads)) => (i, (norm_typ tye (#headT (#1 (the (Nodetab.lookup nodes i)))),
          reads))) answers;
      fun undecided i st =
        (case Nodetab.lookup (#nodes (#core ops st)) i of SOME (_, Open _) => true | _ => false);
      fun apply (i, (Node_Kinds.Decide t, _)) (changed, st) =
            if undecided i st then (true, audited_decide env ops i t st) else (changed, st)
        | apply (i, (Node_Kinds.Refine U, _)) (changed, st) =
            if undecided i st then (true, #refine ops i U st) else (changed, st)
        | apply (_, (Node_Kinds.Wait, _)) result = result;
    in fold apply answers (false, #stamp ops stamps (! reader) st) end;


(*the coercions of the insertion points: a function of the marker and its two types*)
fun coercion_builder (env: env) (st: state) =
  let
    val thy = Proof_Context.theory_of (#ctxt env);
    val tmaps = #tmaps (#data env);
    val norm = norm_typ (#tye st);
    fun identity T = Abs (Name.uu, T, Bound 0);
    fun closed t = Envir.eta_contract (Envir.beta_norm t);
    fun app NONE t = t
      | app (SOME co) t = Term.betapply (co, t);

    (*the coercion from S to T at an origin; NONE: the identity*)
    fun build (m, path) (S, T) =
      if S = T then NONE
      else
        (case Origtab.lookup (#recs st) (m, path) of
          SOME (co, src, tgt) =>
            let
              val inner = build (m, ~1 :: path) (S, norm src);
              val outer = build (m, ~2 :: path) (norm tgt, T);
              val co' = Term.map_types norm co;
            in
              SOME (closed (Abs (Name.uu, S, app outer (Term.betapply (co', app inner (Bound 0))))))
            end
        | NONE =>
            (case (S, T) of
              (Type (a, As), Type (b, Bs)) =>
                (case (a = b, Symtab.lookup tmaps a) of
                  (true, SOME (tmap, vs)) =>
                    let
                      fun arg (i, (v, (A, B))) =
                        (case v of
                          COVARIANT =>
                            SOME (the_default (identity A) (build (m, i :: path) (A, B)), A --> B)
                        | CONTRAVARIANT =>
                            SOME (the_default (identity B) (build (m, i :: path) (B, A)), B --> A)
                        | _ => NONE);
                      val args = map_filter I (map_index arg (vs ~~ (As ~~ Bs)));
                      val tyenv =
                        Sign.typ_match thy (fastype_of tmap, map snd args ---> S --> T)
                          Vartab.empty;
                      val tmap' = Envir.subst_term_types tyenv tmap;
                    in SOME (closed (Term.betapplys (tmap', map fst args))) end
                | _ => raise Fail "Coercion_Prototype: no coercion recorded at an insertion point")
            | _ => raise Fail "Coercion_Prototype: no coercion recorded at an insertion point"));
  in fn (m, S, T) => build (m, []) (norm S, norm T) end;

(*11.5 at -100: the kinds see copy, the state st solved to the end with the undecided nodes'
  results as plain parameters (an error of the copy is the error of the batch), and its batch with
  the coercions inserted; what inst enters in the copy's tables is discarded; the answers apply to
  st itself, each to a node that is still undecided.  batch: the working batch*)
fun final_round (env: env) (ops: 'st node_ops) batch (copy: state) st =
  let
    val {nodes, ...} = #core ops st;
    val {node_looks, copies, final_rounds, ...} = #counts env;
    val build = coercion_builder env copy;
    fun the_batch ids () = kind_batch (#ctxt env) (#tye copy) nodes (SOME build) batch ids;
    fun undecided st i =
      (case Nodetab.lookup (#nodes (#core ops st)) i of SOME (_, Open _) => true | _ => false);
    fun apply decides st =
      #forced ops (fold (fn (i, t) => fn st =>
        if undecided st i then audited_decide env ops i t st else st) decides st);
  in
    count copies 1; count final_rounds 1; count node_looks (Nodetab.size nodes);
    final_round_by (#ctxt env) (#kinds env) (#memo env) (#counts env) true (#tye copy) nodes
      (Unsynchronized.ref (#tables copy, #idx copy)) the_batch apply (open_nodes nodes) st
  end;

(*the reference solver: the nodes a fixpoint examines by a sweep*)
fun reference_nodes (env: env) batch : state node_steps =
  let val ops = reference_node_ops env in
   {examination = fn st => examine_nodes env ops (due_nodes env st) st,
    final_round = fn st =>
      let val copy = solve env (map_nodes drop_open st)
      in final_round env ops batch copy st end}
  end;

(*the incremental solver: the copy of a final round is an incremental state, solved by it*)
fun fast_nodes (env: env) batch : fstate node_steps =
  let val ops = fast_node_ops env in
   {examination = fn fst => examine_nodes env ops (examined_nodes env fst) fst,
    final_round = fn fst =>
      let
        val copy =
          fast_rounds env NONE 0 Vartab.empty (edit fst (fn m =>
            let val core = ! (#core m) in
              count (#node_looks (#counts env)) (Nodetab.size (#nodes core));
              List.app (close_node m) (open_nodes (#nodes core));
              on_core env m [] (map_nodes drop_open)
            end));
      in final_round env ops batch copy fst end}
  end;

(*11.6: every kind, on all its decided nodes at their final types, nodes found in decided terms
  included, answers the term it decided*)
fun last_check (env: env) batch (st: state) =
  let
    val decided = Nodetab.make (decisions (#nodes st));
    val build = coercion_builder env st;
    fun the_batch ids () = kind_batch (#ctxt env) (#tye st) (#nodes st) (SOME build) batch ids;
    fun confirmed (i, Node_Kinds.Decide t) = t aconv the (Nodetab.lookup decided i)
      | confirmed _ = false;
    fun check (kind, ids) =
      if forall confirmed
        (ids ~~ examine_final (#ctxt env) (#memo env) (#counts env) (#tye st) (#nodes st)
          (Unsynchronized.ref (#tables st, #idx st)) (the_batch ids) kind ids)
      then ()
      else clash 7 (K "the last check of the deferred nodes rejects a decision");
  in List.app check (by_kind (#kinds env) (#nodes st) (Nodetab.keys decided)) end;


(** insertion **)

fun insert_coercions (env: env) (st: state) =
  write_batch (#nodes st) (SOME (coercion_builder env st)) (K false)
    (fn _ => raise Fail "Coercion_Prototype: an undecided node at the insertion");


(** the inference of a batch **)

(*the types of the free and schematic variables and the type slots of a prepared batch (section
  0); kinds: those whose nodes the inference handles*)
fun variable_types ctxt kinds ts =
  let
    (*a term binding is typed like a constant, a schematic variable that heads nodes is no
      variable (11.4)*)
    fun add_types (Free (_, T)) = cons T
      | add_types (v as Var (xi, T)) =
          (case Proof_Context.def_type ctxt xi of
            SOME (Type ("_polymorphic_", _)) => I
          | _ => if is_some (node_of ctxt kinds v) then I else cons T)
      | add_types (Abs (_, T, b)) = cons T #> add_types b
      | add_types (t $ u) = add_types t #> add_types u
      | add_types _ = I;
  in fold add_types ts [] end;

(*the tables of the preparation of raw_ts into ts, rebuilt by a walk over both: stock's
  Type_Infer_Context.prepare does not return them (draft section 11)*)
fun prepared_tables ctxt raw_ts ts : tables =
  let
    fun var_type xi = the_default dummyT (Proof_Context.def_type ctxt xi);
    val constrain_vars = Term.map_aterms
      (fn Free (x, T) => Type.constraint T (Free (x, var_type (x, ~1)))
        | Var (xi, T) => Type.constraint T (Var (xi, var_type xi))
        | _ => raise Same.SAME);
    fun typ (TVar (xi, _)) U = if Type_Infer.is_param xi then apfst (Vartab.update (xi, U)) else I
      | typ (Type (_, Ts)) (Type (_, Us)) =
          if length Ts = length Us then fold2 typ Ts Us else I
      | typ _ _ = I;
    fun var xi (Free (_, P)) = apsnd (Vartab.update (xi, P))
      | var xi (Var (_, P)) = apsnd (Vartab.update (xi, P))
      | var _ _ = I;
    fun variable xi (Const ("_type_constraint_", T') $ v) T = typ T (domain_type T') #> var xi v
      | variable xi v _ = var xi v;
    fun walk (Const ("_type_constraint_", T) $ t) (Const ("_type_constraint_", T') $ t') =
          typ (domain_type T) (domain_type T') #> walk t t'
      | walk (Const (_, T)) (Const ("_type_constraint_", T') $ _) = typ T (domain_type T')
      | walk (Free (x, T)) u = variable (x, ~1) u T
      | walk (Var (_, Type ("_polymorphic_", _))) _ = I
      | walk (Var (xi, T)) u = variable xi u T
      | walk (Abs (_, T, t)) (Abs (_, T', t')) = typ T T' #> walk t t'
      | walk (t $ u) (t' $ u') = walk t t' #> walk u u'
      | walk _ _ = I;
    val raw_ts' = map constrain_vars (burrow_types (Syntax.check_typs ctxt) raw_ts);
    val (params, vars) = fold2 walk raw_ts' ts (Vartab.empty, Vartab.empty);
  in {params = params, vars = vars} end;

fun make_env ctxt kinds memo counts ts : env =
  let
    val (data, derived) = Data.get (Context.Proof ctxt);
    val {closed, above, below, first_step, fun_edges, depth} = Lazy.force derived;
    (*the deepest type of the batch, and the size of its types*)
    fun limit () =
      let
        val (batch_depth, size) =
          fold (fold_types (fn T => fn (d, n) =>
            (Integer.max (typ_depth T) d, n + Term.size_of_typ T))) ts (0, 0);
      in (batch_depth + depth + 1) * (size + 1) end;
  in
    {ctxt = ctxt, data = data, closed = closed, above = above, below = below,
     first_step = first_step,
     fun_edges = fun_edges,
     limit = once limit,
     solver = Config.get ctxt solver, check = Config.get ctxt check_mode, kinds = kinds,
     memo = memo, counts = counts}
  end;

(*report: what to do with the operation counts of the solver, when it ran: those of both versions
  (with the counts of the deferred nodes when the batch has some), and those of the incremental
  one; they are made when report asks for them.  Result: the reading, the decided terms of the
  nodes by number*)
fun infer_prepared report ctxt raw_ts (idx, ts) =
  let
    fun finish tye us = #2 (Type_Infer.finish ctxt tye ([], us));
    val kinds = Node_Kinds.active_kinds ctxt;
    val with_nodes = exists (has_node ctxt kinds) ts;
    val tables =
      if with_nodes then prepared_tables ctxt raw_ts ts
      else {params = Vartab.empty, vars = Vartab.empty};
    val memo = Unsynchronized.ref [];
    (*of the whole check: the attempt and the solver*)
    val counts = new_counts ();
    (*7.1: with nodes, the inference that handles them, with its final rounds*)
    val attempt =
      if with_nodes then
        SOME (infer_nodes ctxt kinds memo counts false tables (ts, idx)) handle CLASH _ => NONE
      else
        SOME (#1 (plain_infer ctxt ts idx), ts, []) handle PLAIN_FAILED => NONE;
  in
    (case attempt of
      SOME (tye, us, decisions) =>
        (if with_nodes then
          report (fn () =>
            let
              val {final_rounds, examinations, node_looks, ...} = counts;
              val cs =
                [("final rounds", ! final_rounds), ("examinations", ! examinations),
                 ("deferred nodes looked at", ! node_looks)];
            in (cs, cs) end)
         else ();
         (finish tye us, decisions))
    | NONE =>
        let
          val env = make_env ctxt (if with_nodes then kinds else []) memo counts ts;
          val st0: state =
            {tye = Vartab.empty, idx = idx, cs = [], obls = [], recs = Origtab.empty,
             markers = 0, created = 0, nodes = Nodetab.empty, var_heads = Vartab.empty,
             tables = tables, var_types = variable_types ctxt (#kinds env) ts};
          val {rounds, trials, region_visits, written_trials, steps, index_updates, looks,
            trial_steps, updates, heads, cycle_steps, against_order, order_updates, merge_entries,
            touched, waiting_steps, obligation_steps, type_nodes, sweep_reads, pass_reads,
            budget, examinations, node_looks, final_rounds, copies, ...} = #counts env;
          val generated = Unsynchronized.ref 0;
          fun counts created =
            report (fn () =>
             (the_list (Option.map (pair "parameters created") created) @
              [("is the limit on created parameters", #limit env ()), ("rounds", ! rounds),
               ("fit trials", ! trials),
               ("parameters visited for condition 3", ! region_visits),
               ("trial constraints of step 2b", ! written_trials)] @
              (if with_nodes then
                [("solves", 1 + ! copies), ("final rounds", ! final_rounds),
                 ("examinations", ! examinations)]
               else []),
              [("subtype constraints generated", ! generated), ("rounds", ! rounds),
               ("fit trials", ! trials), ("constraint steps", ! steps),
               ("constraint steps in trials", ! trial_steps),
               ("updates of the occurrence index", ! index_updates),
               ("constraints and obligations the worklist rule looks at", ! looks),
               ("counter, flag, property and mark updates", ! updates),
               ("heads looked at", ! heads),
               ("parameters visited for condition 3", ! region_visits),
               ("steps of the search of the order", ! cycle_steps),
               ("constraints that enter against the order", ! against_order),
               ("labels of the order written", ! order_updates),
               ("constraints a merge enters into the order", ! merge_entries),
               ("constraints and obligations touched by applying a log", ! touched),
               ("steps of sweeps of waiting parts", ! waiting_steps),
               ("obligation steps", ! obligation_steps),
               ("type nodes normalized", ! type_nodes),
               ("constraints and parameters read by a sweep of G", ! sweep_reads),
               ("constraints read by passes of the forced steps", ! pass_reads)] @
              (if with_nodes then
                [("copies solved for final rounds", ! copies), ("final rounds", ! final_rounds),
                 ("examinations", ! examinations), ("deferred nodes looked at", ! node_looks)]
               else [])));
          val fast = #solver env = "fast";
          val st1 =
            written_types env
              (if fast then core_of o forced_fast env o start env Vartab.empty else forced env)
              ts st0;
          val (number, _) = numbering [];
          val (ts', st2) = fold_map (fn t => fn st => let val (t', _, st') = generate env number t st
            in (t', st') end) ts st1;
          val _ = generated := length (#cs st2);
          val _ = audit_start ctxt "solver" (K (#nodes st2)) ts';
          fun nodes_of steps = if with_nodes then SOME (steps env ts') else NONE;
          (*auto: a small batch by the sweeps of the reference solver, while they have read at
            most a bound proportional to its constraints; then, and for a batch that is not small,
            the incremental solver, which goes on from the last fixpoint of the sweeps*)
          fun solve_auto st =
            let
              val n = length (#cs st);
              (*the last fixpoint of the sweeps, and the counts at it*)
              fun at p = (p, saved_counts (#counts env));
              val point = Unsynchronized.ref (at (0, Vartab.empty: chosen, st));
              fun incremental () = solve_fast env (nodes_of fast_nodes) (#1 (! point));
              val left = Unsynchronized.ref (Config.get ctxt takeover);
              fun fixpoint p =
                (point := at p; if ! left = 0 then raise OVER_BUDGET else left := ! left - 1);
            in
              if n > Config.get ctxt small then incremental ()
              else
                (budget :=
                  ! sweep_reads + ! pass_reads + Config.get ctxt sweeps * n +
                    Config.get ctxt sweeps0;
                 solve_by env (nodes_of reference_nodes) fixpoint st
                   handle OVER_BUDGET => (budget := ~1; #2 (! point) (); incremental ()))
            end;
          val st3 =
            (case #solver env of
              "fast" => solve_fast env (nodes_of fast_nodes) (0, Vartab.empty, st2)
            | "auto" => solve_auto st2
            | _ => solve_by env (nodes_of reference_nodes) (K ()) st2)
            |> with_nodes ? tap (last_check env ts')
            handle exn as CLASH _ => (counts NONE; Exn.reraise exn);
          val ts'' = insert_coercions env st3 ts';
          val _ = counts (SOME (#created st3));
        in (finish (#tye st3) ts'', decisions (#nodes st3)) end)
  end;

fun infer_decisions report ctxt raw_ts =
  infer_prepared report ctxt raw_ts (Type_Infer_Context.prepare ctxt raw_ts);

fun infer_report report ctxt = #1 o infer_decisions report ctxt;

fun infer_clash ctxt =
  infer_report (fn counts =>
    if Config.get ctxt trace then
      tracing ("coercion prototype: " ^
        commas (map (fn (name, n) => string_of_int n ^ " " ^ name) (#1 (counts ()))))
    else ()) ctxt;

fun infer ctxt ts =
  infer_clash ctxt ts
    handle CLASH (_, msg) => error ("Type unification failed: " ^ msg ());

(*empty when plain type inference reads the batch; the attempt's counts on the nodes when it reads
  a batch with nodes*)
fun gen_infer_counts which ctxt ts =
  let
    val result = Unsynchronized.ref [];
    val _ =
      (infer_report (fn counts => result := which (counts ())) ctxt ts; ()) handle CLASH _ => ();
  in ! result end;

val infer_counts = gen_infer_counts #1;
val infer_operation_counts = gen_infer_counts #2;

(** the audit of R1 (draft 4.5) **)

(*the batch ts with every node that has a decision written out (E(C)), nodes found in decided terms
  included, numbered as the inferences number them; write i d t n acc: the decided term t of node i
  at depth d applied to placeholders for its n arguments.  Result: the batch, the nodes without a
  decision, acc*)
fun write_out ctxt decided write ts acc =
  let
    val kinds = Node_Kinds.active_kinds ctxt;
    fun walk number d t (undecided, acc) =
      (case node_of ctxt kinds t of
        SOME (_, h, args) =>
          let
            val i = number ();
            val (args', (undecided', acc')) = fold_map (walk number d) args (undecided, acc);
          in
            (case decided i of
              NONE => (Term.list_comb (h, args'), (i :: undecided', acc'))
            | SOME u =>
                let
                  val (app, acc'') = write i d u (length args) acc';
                  val (app', state) = walk (#1 (numbering i)) d app (undecided', acc'');
                in (subst_args i args' app', state) end)
          end
      | NONE =>
          (case t of
            f $ u =>
              let
                val (f', state) = walk number d f (undecided, acc);
                val (u', state') = walk number d u state;
              in (f' $ u', state') end
          | Abs (x, T, b) =>
              let val (b', state) = walk number (d + 1) b (undecided, acc)
              in (Abs (x, T, b'), state) end
          | _ => (t, (undecided, acc))));
    val (ts', (undecided, acc')) = fold_map (walk (#1 (numbering [])) 0) ts ([], acc);
  in (ts', rev undecided, acc') end;

fun placeholders i n = map (fn k => arg_placeholder i (k, dummyT)) (0 upto n - 1);

(*E(C) as a term for ordinary type inference (check 3): each decided term as its kind wrote it, its
  levels as indices, and each of its type variables that is no parameter a written parameter of its
  own at this node (rule 2's new instance); NONE when a node has no decision*)
fun explicit ctxt decided ts =
  let
    fun rename i =
      Term.map_types (Term.map_atyps (fn T as TVar (xi as (a, j), S) =>
          if Type_Infer.is_param xi then T else TVar (("?" ^ a ^ "_ec" ^ spell_numbers i, j), S)
        | T => T));
    fun write i d u n () = (Term.betapplys (rename i (flip_levels d u), placeholders i n), ());
    val (ts', undecided, ()) = write_out ctxt (AList.lookup (op =) decided) write ts ();
  in if null undecided then SOME ts' else NONE end;

(*plain E(C) read by the engine (check 2): the prepared batch with each decided term read at its
  node by rules 1 to 4 (read_decided), the equations they make solved, then read by the engine's
  ordinary rules; NONE when a node has no decision*)
fun plain_reading ctxt decided raw_ts =
  let
    val (idx, ts) = Type_Infer_Context.prepare ctxt raw_ts;
    val head = is_some o node_of ctxt (Node_Kinds.active_kinds ctxt);
    fun write i d u n (tables, idx, tye) =
      let
        val ((t', eqs, _, _), (tables', idx')) = read_decided ctxt head d u (tables, idx);
        val (tye', idx'') =
          fold (strong_unify ctxt) eqs (tye, idx') handle NO_UNIFIER msg => clash 0 msg;
      in (Term.betapplys (t', placeholders i n), (tables', idx'', tye')) end;
    val (ts', undecided, (_, idx', tye)) =
      write_out ctxt (AList.lookup (op =) decided) write ts
        (prepared_tables ctxt raw_ts ts, idx, Vartab.empty);
  in
    if null undecided then
      SOME (#1 (infer_prepared (K ()) ctxt raw_ts (idx', map (norm_term tye) ts')))
    else NONE
  end handle CLASH (_, msg) => error ("Type unification failed: " ^ msg ());

(*the reading of E(C) relative to the choices made before the decisions (check 1): the solver's
  working batch with each node written as its decided application as generated, generated by 7.3
  under the substitution of st, the solver's state at its last decision, F3 taking the instance
  that the records of st hold at the place where the engine generated the same constraint; each
  decided node's operand types bound its arguments' types, without insertion points; solved from
  scratch by the reference solver*)
fun relative_reading ctxt generated (st: state) =
  let
    val nodes = #nodes st;
    fun undecided i _ _ = raise Fail ("relative_reading: node " ^ spell_numbers i ^ " undecided");
    fun keep (m, S, T) = SOME (Free (marker_name m, S --> T));
    val marked = write_batch_by true nodes (SOME keep) (K false) undecided generated;
    val plain = write_batch_by true nodes NONE (K false) undecided generated;
    val env = make_env ctxt [] (Unsynchronized.ref []) (new_counts ()) plain;
    val st0 =
      st |> map_cs (K []) |> map_obls (K []) |> map_recs (K Origtab.empty) |> map_created (K 0)
      |> map_nodes (K Nodetab.empty) |> map_var_heads (K Vartab.empty)
      |> map_var_types (K (variable_types ctxt [] plain));
    val (ts, st1) =
      fold_map (fn t => fn st =>
        let val (t', _, st') = generate_by env false (#1 (numbering [])) (K (K ())) true [] NONE t st
        in (t', st') end) plain st0;
    (*the engine's marker at each marker of the generation*)
    fun marker_of (Free (x, Type ("fun", _)) $ u) = Option.map (rpair u) (dest_marker x)
      | marker_of _ = NONE;
    fun pairs t t' =
      (case (marker_of t, marker_of t') of
        (SOME (m, u), SOME (m', u')) => cons (m, m') #> pairs u u'
      | (SOME (_, u), NONE) => pairs u t'
      | (NONE, SOME (_, u')) => pairs t u'
      | (NONE, NONE) =>
          (case (t, t') of
            (f $ u, f' $ u') => pairs f f' #> pairs u u'
          | (Abs (_, _, b), Abs (_, _, b')) => pairs b b'
          | _ => I));
    (*the markers of the operands of a node's spine*)
    fun operand_markers spine n =
      let
        fun dest (t as f $ u) ms =
              (case marker_of t of
                SOME (_, v) => dest v ms
              | NONE => dest f (Option.map #1 (marker_of u) :: ms))
          | dest _ ms = ms;
        val ms = dest spine [];
        val k = length ms - n;
      in if k >= 0 then drop k ms else replicate (~ k) NONE @ ms end;
    fun operands (_, ({spine, args, argTs, doms, ...}, Done _)) =
          fold2 (fn (A, D) => fn m => fn (cs, (k, ps)) =>
              ({lhs = A, rhs = D, origin = (k, [])} :: cs,
               (k + 1, (case m of SOME m' => (m', k) :: ps | NONE => ps))))
            (argTs ~~ doms) (operand_markers spine (length args))
      | operands _ = I;
    val (operand_cs, (next, ps)) =
      Nodetab.fold operands nodes ([], (#markers st1, fold2 pairs marked ts []));
    val regen = fold Inttab.update ps Inttab.empty;
    val recs =
      Origtab.fold (fn ((m, path), r) =>
          (case Inttab.lookup regen m of
            SOME m' => Origtab.update ((m', path), r)
          | NONE => I))
        (#recs st) Origtab.empty;
    val st2 = st1 |> map_recs (K recs) |> map_cs (append operand_cs) |> map_markers (K next);
    val st3 = solve env st2;
  in #2 (Type_Infer.finish ctxt (#tye st3) ([], insert_coercions env st3 ts)) end;

(*a reading by check (the engine's check at -100, or stage 0) with what the audit needs: the
  inference that read the batch or ended in its error, its decisions (with the decisions whose
  application failed, after those of the decided nodes), and, when the solver read it, the reading
  of E(C) relative to the choices*)
fun audit_reading check ctxt ts =
  let
    val a: audit =
     {inference = Unsynchronized.ref "", nodes = Unsynchronized.ref (K Nodetab.empty),
      tried = Unsynchronized.ref [], generated = Unsynchronized.ref [],
      states = Unsynchronized.ref []};
    val reading = Exn.result (check (Audit_Data.put (SOME a) ctxt)) ts;
    val nodes = ! (#nodes a) ();
    val decided = decisions nodes;
    val failed =
      fold (fn (i, t) => fn ds =>
          if AList.defined (op =) decided i orelse AList.defined (op =) ds i then ds
          else ds @ [(i, t)])
        (rev (! (#tried a))) [];
    val relative =
      (case (reading, ! (#inference a), ! (#states a)) of
        (Exn.Res _, "solver", st :: _) => SOME (fn () => relative_reading ctxt (! (#generated a)) st)
      | _ => NONE);
  in
   {reading = reading, inference = ! (#inference a), decisions = decided @ failed,
    failed = map #1 failed, relative = relative}
  end;
(** the checks **)

(*11.7: under stock's inference (here: the prototype off, coercions on) a batch with a node of an
  active kind is an error, whose text the kind's report gives*)
fun reject_under_legacy ctxt ts =
  (case Node_Kinds.active_kinds ctxt of
    [] => ()
  | kinds =>
      let
        fun collect t =
          (case node_of ctxt kinds t of
            SOME (name, h, args) => cons (name, (strip_head h, args)) #> fold collect args
          | NONE =>
              (case t of
                u $ v => collect u #> collect v
              | Abs (_, _, b) => collect b
              | _ => I));
        val found = rev (fold collect ts []);
        fun report (name, kind: Node_Kinds.node_kind) =
          (case filter (fn (name', _) => name' = name) found of
            [] => ()
          | ns =>
              #report kind ctxt Node_Kinds.Legacy
                (map (fn (_, (h, args)) => {head = h, typ = fastype_of h, args = K args, inst = I})
                  ns));
      in List.app report kinds end);

(*at stage -101: stock's check at -100 then does nothing for the batch*)
fun check ts ctxt =
  if not (Config.get ctxt Subtyping.coercion_enabled) then NONE
  else if not (Config.get ctxt enabled) then (reject_under_legacy ctxt ts; NONE)
  else
    let val ts' = infer ctxt ts in
      if eq_list (op aconv) (ts, ts') then NONE
      else SOME (ts', Config.put Subtyping.coercion_enabled false ctxt)
    end;

(*11.3 at stage -1 (the patch: at stage 0, instead of plain type inference): stock's standard check
  at stage 0 then sees a batch without nodes*)
fun check_nodes ts ctxt =
  let val kinds = Node_Kinds.active_kinds ctxt in
    if not (exists (has_node ctxt kinds) ts) then NONE
    else
      let
        val (idx, ts1) = Type_Infer_Context.prepare ctxt ts;
        val (tye, ts2, _) =
          infer_nodes ctxt kinds (Unsynchronized.ref []) (new_counts ()) true
            (prepared_tables ctxt ts ts1) (ts1, idx)
            handle CLASH (_, msg) => error ("Type unification failed: " ^ msg ());
        val ts' = #2 (Type_Infer.finish ctxt tye ([], ts2));
      in if eq_list (op aconv) (ts, ts') then NONE else SOME (ts', ctxt) end
  end;

val _ =
  Theory.setup (Context.theory_map
    (Syntax_Phases.term_check' ~101 "coercion_prototype" check #>
     Syntax_Phases.term_check' ~1 "coercion_prototype_nodes" check_nodes));

end;
