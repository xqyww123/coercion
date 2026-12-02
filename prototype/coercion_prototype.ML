(*  Title:      contrib/coercion/prototype/coercion_prototype.ML

User-space prototype of the coercion inference of ai-artifacts/COERCION_PLAN.md (stage 0a: the
engine without deferred nodes), for stock Isabelle2026.  It has two solvers.  The reference version
computes every round of choice steps from the definitions by a sweep of the constraints.  The
incremental version (7.5, 7.6 "how these rounds are computed") runs the forced steps by a worklist
with a maintained topological order, and serves the rounds from data it maintains.
*)

signature COERCION_PROTOTYPE =
sig
  datatype variance = COVARIANT | CONTRAVARIANT | INVARIANT | INVARIANT_TO of typ
  datatype coerce_arg = PERMIT | FORBID | LEAVE
  val enabled: bool Config.T
  val trace: bool Config.T
  val solver: string Config.T
  val check_mode: string Config.T
  val add_coercion: term -> Context.generic -> Context.generic
  val add_type_map: term -> Context.generic -> Context.generic
  val add_coerce_args: string * coerce_arg list -> Context.generic -> Context.generic
  exception CLASH of int * (unit -> string)
  val infer_clash: Proof.context -> term list -> term list  (*exception CLASH*)
  val infer: Proof.context -> term list -> term list
  val infer_counts: Proof.context -> term list -> (string * int) list
  val infer_operation_counts: Proof.context -> term list -> (string * int) list
  val check: term list -> Proof.context -> (term list * Proof.context) option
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
  in
    {closed = closed,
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

(*"reference" or "fast" (the incremental version)*)
val solver = Attrib.setup_config_string \<^binding>\<open>coercion_prototype_solver\<close> (K "reference");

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


(* unification with sorts: a copy of Type_Infer_Context.unify, which is not exported *)

exception NO_UNIFIER of string;

(*assign_first (xi, yi): of two parameters, xi is the one assigned (stock: always)*)
fun strong_unify_by ctxt assign_first =
  let
    val thy = Proof_Context.theory_of ctxt;
    val arity_sorts = Proof_Context.arity_sorts ctxt;

    fun not_of_sort x S' S =
      "Variable " ^ x ^ "::" ^ Syntax.string_of_sort ctxt S' ^ " not of sort " ^
        Syntax.string_of_sort ctxt S;

    fun meet (_, []) tye_idx = tye_idx
      | meet (Type (a, Ts), S) tye_idx =
          meets (Ts, arity_sorts a S handle ERROR msg => raise NO_UNIFIER msg) tye_idx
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
          if xi = xi' then raise NO_UNIFIER "Occurs check!"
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
            raise NO_UNIFIER
              ("Clash of types " ^ show_tycon (a, Ts) ^ " and " ^ show_tycon (b, Us))
          else fold unif (Ts ~~ Us) env
      | ((_, T), (_, U)) => if T = U then env else raise NO_UNIFIER "");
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
  sweep_reads: int Unsynchronized.ref,  (*a constraint a sweep of G reads*)
  in_trial: int Unsynchronized.ref,  (*the depth of trials*)
  smaller_head_set: string option Unsynchronized.ref};  (*T14 (b): first maintained head set
    smaller than the swept one*)

fun count (r: int Unsynchronized.ref) n = r := ! r + n;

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
  sweep_reads = Unsynchronized.ref 0, in_trial = Unsynchronized.ref 0,
  smaller_head_set = Unsynchronized.ref NONE};

type env =
 {ctxt: Proof.context,
  data: data,
  closed: int Graph.T,  (*the transitive closure of the graph of the data*)
  first_steps: string Symreltab.table Unsynchronized.ref,  (*the second head of the first
    irreducible path of a pair of heads, once asked for*)
  fun_edges: bool,  (*some coercion leads into "fun"*)
  var_types: typ list,  (*the types of the free and schematic variables and the type slots*)
  limit: int,  (*on the parameters the solver may create*)
  solver: string,
  check: string,
  counts: counts};

(*the same surroundings with counts of their own: what a check computes is not counted*)
fun uncounted
    ({ctxt, data, closed, first_steps, fun_edges, var_types, limit, solver, check, ...}: env)
    : env =
  {ctxt = ctxt, data = data, closed = closed, first_steps = first_steps, fun_edges = fun_edges,
   var_types = var_types, limit = limit, solver = solver, check = check, counts = new_counts ()};

(*the parameters of types, with the substitution applied*)
fun params_of (env: env) tye Ts =
  let val Us = map (norm_typ tye) Ts in
    count (#type_nodes (#counts env)) (fold (Integer.add o Term.size_of_typ) Us 0);
    filter (Type_Infer.is_param o #1) (fold Term.add_tvarsT Us [])
  end;

(*the variables' parameters (section 0)*)
fun var_params (env: env) tye = Vartab.make_set (map #1 (params_of env tye (#var_types env)));

(*f inside a trial*)
fun in_trial (env: env) f x =
  let
    val depth = #in_trial (#counts env);
    val _ = count depth 1;
    val result = Exn.result f x;
    val _ = count depth ~1;
  in Exn.release result end;

fun le_head ({closed, ...}: env) (a, b) = a = b orelse Graph.is_edge closed (a, b);
fun heads_above ({closed, ...}: env) a =
  a :: (Graph.immediate_succs closed a handle Graph.UNDEF _ => []);
fun heads_below ({closed, ...}: env) a =
  a :: (Graph.immediate_preds closed a handle Graph.UNDEF _ => []);

(*the step F3 takes from head a towards head b, with the head it leads to: the coercion declared
  for the pair, else the first one on the first irreducible path, which is a declared one*)
fun coercion_step ({data, closed, first_steps, ...}: env) (a, b) =
  (case Symreltab.lookup (#coes data) (a, b) of
    SOME entry => SOME (entry, b)
  | NONE =>
      if Graph.is_edge closed (a, b) then
        let
          val p =
            (case Symreltab.lookup (! first_steps) (a, b) of
              SOME p => p
            | NONE =>
                let val p = nth (hd (Graph.irreducible_paths closed (a, b))) 1
                in Unsynchronized.change first_steps (Symreltab.update ((a, b), p)); p end);
        in SOME (the (Symreltab.lookup (#coes data) (a, p)), p) end
      else NONE);
fun edge_into ({closed, ...}: env) a =
  not (Graph.is_minimal closed a) handle Graph.UNDEF _ => false;
fun edge_out_of ({closed, ...}: env) a =
  not (Graph.is_maximal closed a) handle Graph.UNDEF _ => false;

fun admits ({ctxt, ...}: env) h S = can (Proof_Context.arity_sorts ctxt h) S;

fun typ_string ({ctxt, ...}: env) tye T =
  let
    val show = Term.map_atyps (fn U => if Type_Infer.is_paramT U then dummyT else U);
  in quote (Syntax.string_of_typ ctxt (show (norm_typ tye T))) end;


(* the solver state *)

type cstr = {lhs: typ, rhs: typ, origin: int * int list};
type obligation = {opT: typ, dom: typ, ran: typ, marker: int};

type state =
 {tye: typ Vartab.table,
  idx: int,
  cs: cstr list,  (*the remaining subtype constraints lhs <: rhs*)
  obls: obligation list,  (*the waiting operator obligations*)
  recs: (term * typ * typ) Origtab.table,  (*the coercion F3 took at an origin, with its two types*)
  markers: int,
  created: int};

fun map_tye_idx f ({tye, idx, cs, obls, recs, markers, created}: state) : state =
  let val (tye', idx') = f (tye, idx)
  in {tye = tye', idx = idx', cs = cs, obls = obls, recs = recs, markers = markers,
    created = created} end;

fun map_cs f ({tye, idx, cs, obls, recs, markers, created}: state) : state =
  {tye = tye, idx = idx, cs = f cs, obls = obls, recs = recs, markers = markers,
   created = created};

fun map_obls f ({tye, idx, cs, obls, recs, markers, created}: state) : state =
  {tye = tye, idx = idx, cs = cs, obls = f obls, recs = recs, markers = markers,
   created = created};

fun map_recs f ({tye, idx, cs, obls, recs, markers, created}: state) : state =
  {tye = tye, idx = idx, cs = cs, obls = obls, recs = f recs, markers = markers,
   created = created};

fun unify_eq_by (env: env) assign_first (T, U) (st: state) =
  map_tye_idx (strong_unify_by (#ctxt env) assign_first (T, U)) st
    handle NO_UNIFIER msg =>
      clash 0 (fn () =>
        if msg <> "" then msg
        else "Clash of types " ^ typ_string env (#tye st) T ^ " and " ^ typ_string env (#tye st) U);

fun unify_eq env = unify_eq_by env (K true);

(*a parameter the solver creates*)
fun fresh (env: env) S ({tye, idx, cs, obls, recs, markers, created}: state) =
  if created >= #limit env then
    clash 6 (K "Coercion inference stopped: these constraints require types of unbounded depth")
  else
    (Type_Infer.mk_param idx S,
      {tye = tye, idx = idx + 1, cs = cs, obls = obls, recs = recs, markers = markers,
       created = created + 1}: state);

(*a parameter of the walk over the text*)
fun fresh_walk S ({tye, idx, cs, obls, recs, markers, created}: state) =
  (Type_Infer.mk_param idx S,
    {tye = tye, idx = idx + 1, cs = cs, obls = obls, recs = recs, markers = markers,
     created = created}: state);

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

val marker_prefix = "_coercion_point_";
fun marker_name i = marker_prefix ^ string_of_int i;
fun dest_marker x = Option.mapPartial Int.fromString (try (unprefix marker_prefix) x);

(*an insertion point around u, whose type S stands where T is expected*)
fun insertion_point (S, T) u ({tye, idx, cs, obls, recs, markers, created}: state) =
  (Free (marker_name markers, S --> T) $ u,
    {tye = tye, idx = idx, cs = {lhs = S, rhs = T, origin = (markers, [])} :: cs, obls = obls,
     recs = recs, markers = markers + 1, created = created}: state);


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
                  val (inst, st') =
                    fold_map (fn (xi, S) => fn st =>
                      let val (T, st') = fresh env S st in ((xi, T), st') end)
                      (Term.add_tvars co []) st;
                  val substT = Term.typ_subst_TVars inst;
                  val src = Type (a, map substT Ts);
                  val tgt = Type (p, map substT Us);
                  val st'' =
                    map_recs (Origtab.update ((m, path), (Term.subst_TVars inst co, src, tgt))) st';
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

(*the parameters of waiting parts; a waiting root that occurs in no constraint is a part by
  itself*)
fun waiting_params env U (st: state) =
  let
    val roots = maps (fn {dom, ran, ...} => map #1 (params_of env (#tye st) [dom, ran])) (#obls st);
    val U' = fold (fn x => Pgraph.default_node (x, ())) roots U;
  in Vartab.make_set (Pgraph.all_succs U' roots) end;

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
  candidates: indexname -> string list,  (*by conditions 1 to 3*)
  bounds: indexname -> typ list,  (*the typed bounds on the side the round comes from*)
  part: indexname -> indexname list};

(*one round of choice steps: the new state*)
fun round (env: env) (ops: 'st ops) (chosen: chosen)
    ({step, selected, param, candidates, bounds, part}: selection) (st: 'st) =
  let
    val {trials, heads, ...} = #counts env;
    val tye = #tye ops st;
    val le = le_head env;

    (*the extremal elements: the minimal ones under le'*)
    fun extremal le' hs =
      (count heads (length hs * length hs);
       filter (fn h => not (exists (fn g => g <> h andalso le' (g, h)) hs)) hs);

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

    val upward = step = 1;
    val le' = if upward then le else le o swap;
    fun assign_all values st' =
      #forced ops (fold (fn (x, h) => #assign ops (param x) h) values st');
    (*the guard (6) ends the inference; it is not "no fit"*)
    fun attempt values =
      (count trials 1; SOME (in_trial env (assign_all values) st))
        handle CLASH (code, msg) => if code = 6 then clash code msg else NONE;
    val choices = map (fn x => (x, candidates x)) selected;
    val least = map (apsnd (extremal le')) choices;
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
          (*the extremal fitting candidates: in an order that extends le', a candidate
            beyond a fitting one already found is not tried*)
          fun fitting_candidates x hs =
            let
              val rank = length o (if upward then heads_below env else heads_above env);
              fun try h found =
                if exists (fn g => le' (g, h)) found then found
                else if is_some (attempt [(x, h)]) then h :: found
                else found;
            in rev (fold try (sort (int_ord o apply2 rank) hs) []) end;
          fun fitting (x, hs) =
            (case fitting_candidates x hs of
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
  U: unit Pgraph.T,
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
    val U = parts_graph env st;
    val waiting = waiting_params env U st;
    val is_var = Vartab.defined (var_params env tye);
    fun has_low x = exists (not o null o typed_lows G) (Pgraph.all_preds G [x]);
    fun has_up x = exists (not o null o #ups o Pgraph.get_node G) (Pgraph.all_succs G [x]);
    fun selects step x =
      not (Vartab.defined waiting x) andalso
        (case step of
          1 =>
            not (null (typed_lows G x)) andalso
              not (exists has_low (Pgraph.immediate_preds G x))
        | 2 => is_var x andalso has_up x andalso not (exists is_var (below G x))
        | _ => has_up x andalso null (Pgraph.immediate_preds G x));
    fun head_set x =
      let val ups = map (head_of tye) (typed_ups G x)
      in filter (fn h => forall (fn u => le_head env (h, u)) ups) (heads_below env (hd ups)) end;
  in
    {G = G, U = U, waiting = waiting, is_var = is_var, has_low = has_low, has_up = has_up,
     selects = selects, head_set = head_set}
  end;

(*the selection of a round by a sweep of G;
  NONE: no choice step selects a parameter*)
fun sweep_selection (env: env) (st: state) : selection option =
  let
    val {region_visits, sweep_reads, ...} = #counts env;
    val _ = count sweep_reads (length (#cs st));
    val {G, U, selects, head_set, ...} = sweep env st;
    val tye = #tye st;
    val info = Pgraph.get_node G;
    fun sort_of x = (case #T (info x) of TVar (_, S) => S | _ => []);
    val all_ups = map (head_of tye) o typed_ups G;
    val le = le_head env;

    fun c1_candidates x =
      let
        val lows = map (head_of tye) (typed_lows G x);
        val region = below G x;
        val _ = count region_visits (length region);
        fun leaves_room h p =
          let val ups = all_ups p in
            exists (fn g => admits env g (sort_of p) andalso forall (fn u => le (g, u)) ups)
              (heads_below env h)
          end;
      in
        heads_above env (hd lows) |> filter (fn h =>
          forall (fn l => le (l, h)) lows andalso admits env h (sort_of x) andalso
          forall (leaves_room h) region)
      end;

    fun c23_candidates x =
      let
        val region = above G x;
        val _ = count region_visits (length region);
        fun leaves_room h p =
          let val ups' = all_ups p in
            exists (fn g => admits env g (sort_of p) andalso forall (fn u => le (g, u)) ups')
              (heads_above env h)
          end;
      in
        head_set x |> filter (fn h =>
          admits env h (sort_of x) andalso
          forall (leaves_room h) (filter (not o null o sort_of) region))
      end;

    fun step_of n selected =
      SOME {step = n, selected = selected, param = #T o info,
        candidates = if n = 1 then c1_candidates else c23_candidates,
        bounds = if n = 1 then typed_lows G else typed_ups G, part = part_of U};

    fun first [] = NONE
      | first (n :: ns) =
          (case filter (selects n) (Pgraph.keys G) of
            [] => first ns
          | selected => step_of n selected);
  in first [1, 2, 3] end;

fun reference_ops (env: env) : state ops =
  {tye = fn st: state => #tye st, assign = assign_head env, forced = forced env};

fun solve (env: env) =
  let
    fun rounds n chosen st =
      let val st1 = forced env st in
        if null (#cs st1) andalso null (#obls st1) then st1
        else
          (case sweep_selection env st1 of
            SOME (sel as {step, selected, ...}) =>
              let
                val _ = trace_round env n sel;
                val st2 = round env (reference_ops env) chosen sel st1;
              in
                count (#rounds (#counts env)) 1;
                rounds (n + 1) (fold (fn x => Vartab.update (x, (n, step))) selected chosen) st2
              end
          | NONE =>
              if not (null (#obls st1)) then
                (*the default of waiting operators: they are functions*)
                rounds n chosen
                  (fold (fn {opT, dom, ran, ...} => unify_eq env (opT, dom --> ran))
                    (#obls st1) st1)
              else
                (*C4: no parameter has a typed bound*)
                rounds n chosen
                  (fold (fn {lhs, rhs, ...} => unify_eq env (lhs, rhs)) (#cs st1) st1))
      end;
  in rounds 0 Vartab.empty end;


(** the incremental solver (7.5; 7.6 "how these rounds are computed") **)

(* its state *)

(*a write to the state; the maintained data take in the writes when the log is applied*)
datatype write =
  Added of int |
  Removed of int * cstr |
  Assigned of indexname |
  Obligation_Added of int |
  Obligation_Resolved of int * obligation;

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
  oocc0: Inttab.set Vartab.table};

(*the constraints are never rewritten: their sides are read with the substitution*)
type fields =
 {core: state,  (*substitution, records, counters; its constraints and obligations are unused*)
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
  {tye = #tye core, idx = #idx core, cs = Inttab.fold (cons o #2) cstrs [],
   obls = Inttab.fold (cons o #2) obls [], recs = #recs core, markers = #markers core,
   created = #created core};

fun deref_param tye xi = Type_Infer.deref tye (TVar (xi, []));

fun occurrences tab xi = the_default Inttab.empty (Vartab.lookup tab xi);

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

(*an operation on the core that may assign parameters of the types Ts*)
fun on_core (env: env) (m: machine) Ts f =
  let
    val core0 = ! (#core m);
    val tye0 = #tye core0;
    val candidates = map #1 (params_of env tye0 Ts);
    val _ = #core m := f core0;
  in note_assigned env m tye0 candidates end;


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

(*the state of the generation: every constraint and obligation is added; vars: the variables'
  parameters; the maintained data have no other initialization*)
fun start (env: env) vars (st: state) : fstate =
  let
    val {tye, idx, cs, obls, recs, markers, created} = st;
    val core = {tye = tye, idx = idx, cs = [], obls = [], recs = recs, markers = markers,
      created = created};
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
      oocc0 = Vartab.empty};
  in
    edit {fields = fields, data = data} (fn m =>
      (List.app (add_constraint env m) (rev cs); List.app (add_obligation env m) (rev obls)))
  end;


(* the maintained data: applying the log *)

fun drop_log fst = edit fst (fn m => #log m := []);

fun apply_log (env: env) (fst as {fields, data}: fstate) : fstate =
  let
    val {core, cstrs, obls, occ, oocc, log, ...} = fields;
    val tye = #tye core;
    val {updates, heads, touched, waiting_steps, ...} = #counts env;
    val {held = held0, succs = succs0, preds = preds0, lower = lower0, upper = upper0,
      counters = counters0, head_sets = head_sets0, vars = vars0, marks = marks0,
      ready = (r1_0, r2_0, r3_0), occ0, oocc0} = data;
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
         | NONE => false))) (occurrences oocc p);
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
          assigned;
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
       ready = (! r1, ! r2, ! r3), occ0 = occ, oocc0 = oocc}}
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
    Inttab.fold (K o check_order) (#cstrs fields) ()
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
          in
            filter (fn h => admits env h (sort_of x) andalso forall (leaves_room h) (pairs x)) hs
          end;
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
      let val (hs, hs') = (#candidates fast x, #candidates swept x) in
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

fun solve_fast (env: env) (st: state) =
  let
    val by_sweep = #check env = "rounds_by_sweep";
    val against_sweep = #check env = "against_sweep";
    fun rounds n chosen fst =
      let
        val fst1 = forced_fast env fst;
        val fst2 = if by_sweep then drop_log fst1 else apply_log env fst1;
        val _ =
          if against_sweep then (check_maintained env fst2; check_candidates env fst2) else ();
        val {cstrs, obls, ...} = #fields fst2;
      in
        if Inttab.is_empty cstrs andalso Inttab.is_empty obls then core_of fst2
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
                    on_core env m [lhs, rhs] (unify env m (lhs, rhs))) cstrs ())))
      end;
    val vars = var_params env (#tye st);
    val result = rounds 0 Vartab.empty (start env vars st);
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

(*also around the operators of the term, down to its head: the parser puts a position constraint
  around a constant written by name, and around one written with mixfix syntax*)
fun strip_param_spine t =
  (case strip_param_constraints t of
    f $ u => strip_param_spine f $ u
  | t' => t');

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


(** generation of constraints **)

fun update_coerce_arg (env: env) old t =
  let
    val coerce_args = the_default [] o Symtab.lookup (#coerce_args (#data env));
    fun update _ [] = old
      | update 0 (coerce :: _) = (case coerce of LEAVE => old | PERMIT => true | FORBID => false)
      | update n (_ :: cs) = update (n - 1) cs;
    val (f, n) = Term.strip_comb (Type.strip_constraints t) ||> length;
  in update n (case f of Const (name, _) => coerce_args name | _ => []) end;

(*the term with its insertion points marked, and its type*)
fun generate (env: env) =
  let
    (*a term of type T where U is expected*)
    fun expect coerce (T, U) t st =
      if coerce then insertion_point (T, U) t st else (t, unify_eq env (T, U) st);

    fun gen _ _ (t as Const (_, T)) st = (t, T, st)
      | gen _ _ (t as Free (_, T)) st = (t, T, st)
      | gen _ _ (t as Var (_, T)) st = (t, T, st)
      | gen bs _ (t as Bound i) st =
          (t, nth bs i handle General.Subscript =>
            error ("Loose bound variable: B." ^ string_of_int i), st)
      | gen bs coerce (Abs (x, S, b)) st =
          let val (b', B, st') = gen (S :: bs) coerce b st
          in (Abs (x, S, b'), S --> B, st') end
      | gen bs coerce (t as c $ u) st =
          (case dest_constraint t of
            SOME (A, _) =>
              (*step 2: the constraint directly around a declared variable is its type*)
              if declared (#ctxt env) u then equation bs coerce c A u st
              else if Type_Infer.is_paramT A then equation bs coerce c A u st
              else
                (case (A, dest_abs_under u) of
                  (Type ("fun", [A1, A2]), SOME (cs, Abs (x, S, b))) =>
                    if is_position_typ A then equation bs coerce c A u st
                    else
                      (*the binder rule*)
                      let
                        val (b', B, st1) = gen (S :: bs) coerce b (unify_eq env (S, A1) st);
                        val (b'', st2) =
                          if Type_Infer.is_paramT A2 then (b', unify_eq env (B, A2) st1)
                          else expect coerce (B, A2) b' st1;
                        val st3 =
                          fold (fn Const (_, Type ("fun", [P, _])) => unify_eq env (P, A)
                            | _ => I) cs st2;
                      in (c $ fold_rev (fn c' => fn t' => c' $ t') cs (Abs (x, S, b'')), A, st3) end
                | _ =>
                    let
                      val (u', U, st1) = gen bs coerce u st;
                      val (u'', st2) = expect coerce (U, A) u' st1;
                    in (c $ u'', A, st2) end)
          | NONE => application bs coerce c u st)

    and equation bs coerce c A u st =
      let val (u', U, st') = gen bs coerce u st
      in (c $ u', A, unify_eq env (U, A) st') end

    and application bs coerce t u st =
      let
        val (t', T, st1) = gen bs coerce t st;
        val coerce' = update_coerce_arg env coerce t;
        val (u', U, st2) = gen bs coerce' u st1;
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
                      |> (fn {tye, idx, cs, obls, recs, markers, created} =>
                        {tye = tye, idx = idx, cs = cs, obls = obls, recs = recs,
                         markers = markers + 1, created = created}))
                  end
                else (t', unify_eq env (T, d --> r) st4)
            | Type (a, _) =>
                if le_head env (a, "fun")
                then insertion_point (T, d --> r) t' st4
                else clash 1 (K "operator not of function type")
            | _ => (t', unify_eq env (T, d --> r) st4));
        (*the elements of a list literal share one instance of Cons*)
        val literal_tail =
          (case strip_param_spine t of
            Const ("List.list.Cons", _) $ _ =>
              (case strip_param_spine u of
                Const ("List.list.Nil", _) => true
              | Const ("List.list.Cons", _) $ _ $ _ => true
              | _ => false)
          | _ => false);
        val (u'', st6) = expect (coerce' andalso not literal_tail) (U, d) u' st5;
      in (t'' $ u'', r, st6) end;
  in gen [] true end;


(** insertion **)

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

fun insert_coercions (env: env) (st: state) =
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

    fun insert (Const ("_type_constraint_", _) $ t) = insert t
      | insert (t as Free (x, Type ("fun", [S, T])) $ u) =
          (case dest_marker x of
            SOME m =>
              (case build (m, []) (norm S, norm T) of
                NONE => insert u
              | SOME co => apply_coercion co (insert u))
          | NONE => (case t of f $ _ => f $ insert u | _ => t))
      | insert (t $ u) = insert t $ insert u
      | insert (Abs (x, T, b)) = Abs (x, T, insert b)
      | insert t = t;
  in map insert end;


(** the inference of a batch **)

fun make_env ctxt ts : env =
  let
    val (data, derived) = Data.get (Context.Proof ctxt);
    val {closed, fun_edges, depth} = Lazy.force derived;
    (*a term binding is typed like a constant, not like a variable*)
    fun var_typ (xi, T) =
      (case Proof_Context.def_type ctxt xi of
        SOME (Type ("_polymorphic_", _)) => I
      | _ => cons T);
    val var_types =
      fold (Term.fold_aterms (fn Free (_, T) => cons T | Var v => var_typ v | _ => I)) ts []
      |> fold (fn t => fn Ts =>
          let
            fun slots (Abs (_, T, b)) = cons T #> slots b
              | slots (t $ u) = slots t #> slots u
              | slots _ = I;
          in slots t Ts end) ts;
    val batch_depth = fold (fold_types (Integer.max o typ_depth)) ts 0;
    val size = fold (fold_types (fn T => fn n => n + Term.size_of_typ T)) ts 0;
  in
    {ctxt = ctxt, data = data, closed = closed, first_steps = Unsynchronized.ref Symreltab.empty,
     fun_edges = fun_edges, var_types = var_types,
     limit = (batch_depth + depth + 1) * (size + 1),
     solver = Config.get ctxt solver, check = Config.get ctxt check_mode, counts = new_counts ()}
  end;

(*report: what to do with the operation counts of the solver, when it ran: those of both versions,
  and those of the incremental one*)
fun infer_report report ctxt raw_ts =
  let
    val (idx, ts) = Type_Infer_Context.prepare ctxt raw_ts;
    fun finish tye us = #2 (Type_Infer.finish ctxt tye ([], us));
  in
    (case SOME (plain_infer ctxt ts idx) handle PLAIN_FAILED => NONE of
      SOME (tye, _) => finish tye ts
    | NONE =>
        let
          val env = make_env ctxt ts;
          val st0: state =
            {tye = Vartab.empty, idx = idx, cs = [], obls = [], recs = Origtab.empty,
             markers = 0, created = 0};
          val {rounds, trials, region_visits, written_trials, steps, index_updates, looks,
            trial_steps, updates, heads, cycle_steps, against_order, order_updates, merge_entries,
            touched, waiting_steps, obligation_steps, type_nodes, sweep_reads, ...} = #counts env;
          val generated = Unsynchronized.ref 0;
          fun counts created =
            report
             (the_list (Option.map (pair "parameters created") created) @
              [("is the limit on created parameters", #limit env), ("rounds", ! rounds),
               ("fit trials", ! trials),
               ("parameters visited for condition 3", ! region_visits),
               ("trial constraints of step 2b", ! written_trials)],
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
               ("constraints read by a sweep of G", ! sweep_reads)]);
          val fast = #solver env = "fast";
          val st1 =
            written_types env
              (if fast then core_of o forced_fast env o start env Vartab.empty else forced env)
              ts st0;
          val (ts', st2) = fold_map (fn t => fn st => let val (t', _, st') = generate env t st
            in (t', st') end) ts st1;
          val _ = generated := length (#cs st2);
          val st3 = (if fast then solve_fast env else solve env) st2
            handle exn as CLASH _ => (counts NONE; Exn.reraise exn);
          val ts'' = insert_coercions env st3 ts';
          val _ = counts (SOME (#created st3));
        in finish (#tye st3) ts'' end)
  end;

fun infer_clash ctxt =
  infer_report (fn (counts, _) =>
    if Config.get ctxt trace then
      tracing ("coercion prototype: " ^
        commas (map (fn (name, n) => string_of_int n ^ " " ^ name) counts))
    else ()) ctxt;

fun infer ctxt ts =
  infer_clash ctxt ts
    handle CLASH (_, msg) => error ("Type unification failed: " ^ msg ());

(*empty when plain type inference reads the batch*)
fun gen_infer_counts which ctxt ts =
  let
    val result = Unsynchronized.ref [];
    val _ = (infer_report (fn counts => result := which counts) ctxt ts; ()) handle CLASH _ => ();
  in ! result end;

val infer_counts = gen_infer_counts #1;
val infer_operation_counts = gen_infer_counts #2;


(** the check at stage -101: stock's check at -100 then does nothing for the batch **)

fun check ts ctxt =
  if Config.get ctxt enabled andalso Config.get ctxt Subtyping.coercion_enabled then
    let val ts' = infer ctxt ts in
      if eq_list (op aconv) (ts, ts') then NONE
      else SOME (ts', Config.put Subtyping.coercion_enabled false ctxt)
    end
  else NONE;

val _ =
  Theory.setup (Context.theory_map (Syntax_Phases.term_check' ~101 "coercion_prototype" check));

end;
