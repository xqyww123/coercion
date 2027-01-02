(*  Title:      contrib/coercion/tests/Tests/t11_kinds.ML

Stand-in node kinds for the tests T11 of ai-artifacts/COERCION_PLAN.md (section 13.5), loaded by
Coercion_Prototype_T11.thy after its constants:
  - "field": decided by the head of the type of its argument (as the field access of dot_syntax);
  - "learn": the same, with a learning run in its examine_final (the D14 form of dot_syntax);
  - "payload": the field kind on a head whose first argument the decided term does not use (as
    dot_syntax's carrier with its payload);
  - "var": a kind whose heads are schematic variables, each with candidates, with Refine; a node
    whose type unifies with several candidates is not decided; where it unifies with none, the
    one candidate that fits (11.2), if exactly one does;
  - "e2" (active under t11_e2): round 8's stand-in of concept's rule E2 for \<preceq> (design D 7): its
    candidates hold a variable of the text whose type it reads with inst;
  - "term": decided by the term of its first argument;
  - "fixed": each head always decided to one term;
  - "tagged": decided by the type that a check before the engine wrote on the tagged terms as a
    written parameter, which it reads with inst; "tagged_final" the same, only in final rounds;
  - "refine_then": a negative control of the audit of R1 that breaks a guarantee of 11.2;
  - "result" (active under t11_result): decided by the head of its result type to a term that
    drops its operand and writes the operand's type on its abstraction; under t11_result_refine it
    first answers Refine with that term's type, as concept does.
The test theory says which stand-in is which text.
*)

structure T11_Kinds =
struct

(* counts and switches *)

(*the counts of a test, kept in its context: other evaluations do not touch them*)
type counts =
 {learning_runs: int Unsynchronized.ref,
  examined_in_learning: int Unsynchronized.ref,  (*calls of the var kind inside a learning run*)
  recognized: int Unsynchronized.ref,  (*calls of recognize, of any kind*)
  fits_raised: string list Unsynchronized.ref};  (*the exceptions that left fits, by name*)

structure Counts = Proof_Data (type T = counts option; fun init _ = NONE);

fun new_counts () : counts =
 {learning_runs = Unsynchronized.ref 0, examined_in_learning = Unsynchronized.ref 0,
  recognized = Unsynchronized.ref 0, fits_raised = Unsynchronized.ref []};

fun count which ctxt =
  (case Counts.get ctxt of
    SOME counts => Unsynchronized.change (which counts) (fn n => n + 1)
  | NONE => ());

val field_active = Attrib.setup_config_bool \<^binding>\<open>t11_field\<close> (K true);
val learn_active = Attrib.setup_config_bool \<^binding>\<open>t11_learn\<close> (K true);
val var_active = Attrib.setup_config_bool \<^binding>\<open>t11_var\<close> (K true);
val term_active = Attrib.setup_config_bool \<^binding>\<open>t11_term\<close> (K true);
val fixed_active = Attrib.setup_config_bool \<^binding>\<open>t11_fixed\<close> (K true);
val tagged_active = Attrib.setup_config_bool \<^binding>\<open>t11_tagged\<close> (K true);
val result_active = Attrib.setup_config_bool \<^binding>\<open>t11_result\<close> (K false);
val e2_active = Attrib.setup_config_bool \<^binding>\<open>t11_e2\<close> (K false);

(*the negative controls of the audit of R1*)
val controls_active = Attrib.setup_config_bool \<^binding>\<open>t11_controls\<close> (K false);

(*the examine_final of the learn kind makes its learning run on all its nodes, and decides each by
  the type learnt (as dot_syntax's, 11.8), instead of only for the nodes their types leave
  undecided*)
val learn_always = Attrib.setup_config_bool \<^binding>\<open>t11_learn_always\<close> (K false);

(*the var kind answers Refine also when T is already an instance of the generalization, as an
  examine by anti-unification may (11.8)*)
val refine_again = Attrib.setup_config_bool \<^binding>\<open>t11_refine_again\<close> (K false);

(*test only: each kind asks fits for the term of each Decide it answers, the var kind also for
  each candidate, and answers as without it: a trial changes nothing (13.5)*)
val probe_fits = Attrib.setup_config_bool \<^binding>\<open>t11_probe_fits\<close> (K false);

(*a negative control of the condition of 11.2 on when a decision may rest on fits (D-F1): the var
  kind asks fits for each candidate first, and decides where exactly one fits*)
val fits_first = Attrib.setup_config_bool \<^binding>\<open>t11_fits_first\<close> (K false);

(*the context of a learning run*)
structure Learning = Proof_Data (type T = bool; fun init _ = false);


(* types *)

(*with the sorts of a class operation*)
fun const name = Const (name, Consts.the_constraint (Sign.consts_of \<^theory>) name);

(*a candidate of type P unifies with T: P, read as the type of a decided term (each type variable
  and dummy type a new parameter, rule 2 of the draft's 4.2), unifies with T, the type variables of
  T that are no parameters fixed*)
fun unifies ctxt T P =
  let
    val T' =
      T |> Term.map_atyps (fn U as TVar (xi as (x, i), S) =>
          if Type_Infer.is_param xi then U else TFree ("'_rigid_" ^ x ^ string_of_int i, S)
        | U => U);
    val maxidx = Term.maxidx_of_typ T';
    val (P', _) =
      Deferred_Node.read_decided_typ P
        ([], [], ({params = Vartab.empty, vars = Vartab.empty}, maxidx + 1));
  in
    can (Sign.typ_unify (Proof_Context.theory_of ctxt) (T', P'))
      (Vartab.empty, Int.max (maxidx, Term.maxidx_of_typ P'))
  end;

(*the least general generalization of types*)
fun lgg Ts =
  let
    val vars = Unsynchronized.ref ([]: (typ list * typ) list);
    fun gen (Ts as Type (a, As) :: _) =
          if forall (fn Type (b, Bs) => a = b andalso length As = length Bs | _ => false) Ts
          then Type (a, map_index (fn (k, _) => gen (map (fn U => nth (dest_Type_args U) k) Ts)) As)
          else var Ts
      | gen Ts = var Ts
    and var Ts =
      (case AList.lookup (op =) (! vars) Ts of
        SOME v => v
      | NONE =>
          let val v = TVar (("'g", length (! vars)), [])
          in Unsynchronized.change vars (cons (Ts, v)); v end);
  in gen Ts end;

fun is_wait Deferred_Node.Wait = true
  | is_wait _ = false;

(*the names of constants and schematic variables in t, without markup*)
fun names t =
  Term.fold_aterms (fn Const (c, _) => cons (Long_Name.base_name c)
    | Var (xi, _) => cons (Term.string_of_vname xi) | _ => I) t [] |> rev |> space_implode " ";

(*with this on, the kinds report nothing, so that the inference's own text is shown (12)*)
val silent_report = Attrib.setup_config_bool \<^binding>\<open>t11_silent_report\<close> (K false);

(*with this on, each node a kind reports is shown with its arguments, the binders at the node in
  place of their bound variables, and then those binders, innermost first*)
val report_binders = Attrib.setup_config_bool \<^binding>\<open>t11_report_binders\<close> (K false);

fun report_by name ctxt (items: (Deferred_Node.node * (string * typ) list) list) =
  if Config.get ctxt silent_report then ()
  else
    let
      fun binder (x, T) = x ^ " :: " ^ Prototype_Readings.string_of_typ ctxt T;
      fun item ({head, args, ...}: Deferred_Node.node, bs) =
        if Config.get ctxt report_binders then
          Prototype_Readings.string_of_term ctxt
            (Term.subst_bounds (map Free bs, Term.list_comb (head, args ()))) ^
          " [" ^ commas (map binder bs) ^ "]"
        else names head;
    in error ("T11 kind " ^ name ^ ": not decided: " ^ commas (map item items)) end;

(*T17: with this on, each kind registered through recording notes its calls of decided*)
val record_decided = Attrib.setup_config_bool \<^binding>\<open>t11_record_decided\<close> (K false);

val decided_log =
  Synchronized.var "T11_Kinds.decided_log" ([]: (string * (term * term) list) list);

(*the calls noted so far, the first first; the log is emptied*)
fun take_decided_log () = Synchronized.change_result decided_log (fn log => (rev log, []));

(*fits, each exception that leaves it noted by name, then raised again*)
fun noted_fits ctxt fits t =
  (case Exn.result fits t of
    Exn.Res b => b
  | Exn.Exn exn =>
      (Option.app (fn {fits_raised, ...} =>
          Unsynchronized.change fits_raised (cons (General.exnName exn))) (Counts.get ctxt);
       Exn.reraise exn));

(*the kind, its calls of decided noted under record_decided: a kind with state, against the
  guarantee of 11.2 on purpose, to observe the calls; the exceptions that leave fits noted; under
  probe_fits, fits asked for the term of each Decide*)
fun recording name (kind: Deferred_Node.node_kind) : Deferred_Node.node_kind =
  {active = #active kind, recognize = #recognize kind,
   examine = fn ctxt => fn {rigid, fits} => fn node =>
    let
      val fits' = noted_fits ctxt fits;
      val decision = #examine kind ctxt {rigid = rigid, fits = fits'} node;
      val _ =
        (case decision of
          Deferred_Node.Decide t => if Config.get ctxt probe_fits then ignore (fits' t) else ()
        | _ => ());
    in decision end,
   examine_final = #examine_final kind, report = #report kind,
   decided = fn ctxt => fn items =>
    (if Config.get ctxt record_decided then
      Synchronized.change decided_log
        (cons (name, map (fn ({head, ...}: Deferred_Node.node, t) => (head, t)) items))
     else ();
     #decided kind ctxt items)};


(* the field kinds: a head stands for "x.f"; the table gives the term of f for each type of the
   object (the domain of the term's type) *)

fun field_decide ctxt fields field T =
  (case T of
    Type ("fun", [O as Type (a, _), _]) =>
      (case filter (fn (f, t) => f = field andalso
          (case domain_type (fastype_of t) of Type (b, _) => a = b | _ => false)) fields of
        [(_, t)] =>
          if unifies ctxt O (domain_type (fastype_of t)) then Deferred_Node.Decide t
          else Deferred_Node.Wait
      | _ => Deferred_Node.Wait)
  | _ => Deferred_Node.Wait);

fun field_of heads (Const (c, _)) = AList.lookup (op =) heads c
  | field_of _ _ = NONE;

(*a learning run on the batch: each node of this kind gets a free head of its own, which is also
  added to the batch as a term; stock's check in a context where this kind is inactive and the
  coercions are off types it; the type of that head then decides the node*)
fun learn ctxt fields heads batch nodes =
  let
    val _ = count #learning_runs ctxt;
    val ts = batch ();
    val used = fold Term.declare_free_names ts (Variable.names_of ctxt);
    val learnt = Unsynchronized.ref ([]: term list);
    fun head_of T =
      let val x = #1 (Name.variant ("learnt" ^ string_of_int (length (! learnt))) used)
      in Free (x, T) |> tap (fn v => Unsynchronized.change learnt (fn vs => vs @ [v])) end;
    fun replace t =
      (case Term.strip_comb t of
        (h as Const (_, T), args) =>
          if is_some (field_of heads h) then Term.list_comb (head_of T, map replace args)
          else Term.list_comb (h, map replace args)
      | (Abs (x, T, b), args) => Term.list_comb (Abs (x, T, replace b), map replace args)
      | (h, args) => Term.list_comb (h, map replace args));
    val ts' = map replace ts;
    val ctxt' =
      ctxt |> Learning.put true |> Config.put Subtyping.coercion_enabled false
      |> Context_Position.set_visible false;
    val types =
      (SOME (map fastype_of (drop (length ts') (Syntax.check_terms ctxt' (ts' @ ! learnt))))
        handle ERROR _ => NONE);
  in
    (case types of
      SOME Ts =>
        if length Ts = length nodes then
          map2 (fn {head, ...} => fn T => field_decide ctxt fields (the (field_of heads head)) T)
            nodes Ts
        else map (K Deferred_Node.Wait) nodes
    | NONE => map (K Deferred_Node.Wait) nodes)
  end;

fun field_kind name active learning heads fields : Deferred_Node.node_kind =
  let
    fun examine ctxt ({head, typ, ...}: Deferred_Node.node) =
      field_decide ctxt fields (the (field_of heads head)) typ;
  in
   {active = fn ctxt => Config.get ctxt active andalso not (learning andalso Learning.get ctxt),
    recognize = fn ctxt => fn t => (count #recognized ctxt; is_some (field_of heads t)),
    examine = fn ctxt => fn _ => examine ctxt,
    examine_final = fn ctxt => fn {batch, ...} => fn nodes =>
      let val by_type = map (examine ctxt) nodes in
        if learning andalso Config.get ctxt learn_always then learn ctxt fields heads batch nodes
        else if not learning orelse not (exists is_wait by_type) then by_type
        else
          map2 (fn d => fn d' => if is_wait d then d' else d) by_type
            (learn ctxt fields heads batch nodes)
      end,
    report = report_by name,
    decided = K (K [])}
  end;

(*a head whose first argument, the payload, the decided term does not use (11.2), as dot_syntax's
  carrier (11.8): pdot pl x is decided as the field f of x*)
fun payload_kind name fields field : Deferred_Node.node_kind =
  let
    fun decide ctxt T =
      (case T of
        Type ("fun", [_, T']) =>
          (case field_decide ctxt fields field T' of
            Deferred_Node.Decide t => Deferred_Node.Decide (Abs ("pl", TVar (("'n", 0), []), t))
          | d => d)
      | _ => Deferred_Node.Wait);
  in
   {active = fn ctxt => Config.get ctxt field_active,
    recognize = fn ctxt => fn t =>
      (count #recognized ctxt; (case t of Const (c, _) => c = name | _ => false)),
    examine = fn ctxt => fn _ => fn {typ, ...} => decide ctxt typ,
    examine_final = fn ctxt => fn _ => map (fn {typ, ...} => decide ctxt typ),
    report = report_by "payload",
    decided = K (K [])}
  end;


(* the var kind: a schematic variable is the head; the table gives its candidates *)

fun var_candidates table (Var ((x, _), _)) = AList.lookup (op =) table x
  | var_candidates _ _ = NONE;

fun var_count ctxt = if Learning.get ctxt then count #examined_in_learning ctxt else ();

(*the one term of ts that fits, if exactly one does*)
fun the_fitting fits ts = (case filter fits ts of [t] => SOME t | _ => NONE);

(*Decide: one candidate unifies; where none does, the one candidate that fits, if exactly one
  does (fits: given in examine only); Refine: several unify, and T is no instance of the
  generalization of their types (always, under t11_refine_again); else Wait.  Under
  t11_fits_first: the one candidate that fits, asked first*)
fun var_decide ctxt fits cands T =
  let
    val _ =
      if Config.get ctxt probe_fits then Option.app (fn f => List.app (ignore o f) cands) fits
      else ();
    fun fitting () = Option.mapPartial (fn f => the_fitting f cands) fits;
    fun by_unification () =
      (case filter (fn c => unifies ctxt T (fastype_of c)) cands of
        [c] => Deferred_Node.Decide c
      | [] => (case fitting () of SOME c => Deferred_Node.Decide c | NONE => Deferred_Node.Wait)
      | cs =>
          let val P = lgg (map fastype_of cs) in
            if not (Config.get ctxt refine_again) andalso
              Sign.typ_instance (Proof_Context.theory_of ctxt) (T, P)
            then Deferred_Node.Wait
            else Deferred_Node.Refine P
          end);
  in
    if Config.get ctxt fits_first then
      (case fitting () of SOME c => Deferred_Node.Decide c | NONE => by_unification ())
    else by_unification ()
  end;

(*its examine_final answers Decide where the type unifies with one candidate, else Wait*)
fun var_kind table : Deferred_Node.node_kind =
  let
    fun cands t = the (var_candidates table t);
    fun decide_only (d as Deferred_Node.Decide _) = d
      | decide_only _ = Deferred_Node.Wait;
  in
   {active = fn ctxt => Config.get ctxt var_active,
    recognize = fn ctxt => fn t => (count #recognized ctxt; is_some (var_candidates table t)),
    examine = fn ctxt => fn {fits, ...} => fn {head, typ, ...} =>
      (var_count ctxt; var_decide ctxt (SOME fits) (cands head) typ),
    examine_final = fn ctxt => fn _ => fn nodes =>
      (var_count ctxt;
       map (fn {head, typ, ...} => decide_only (var_decide ctxt NONE (cands head) typ)) nodes),
    report = report_by "var",
    decided = K (K [])}
  end;

(*the types of placeholders, at a written parameter ?t: an operation and a relation*)
fun operation T = T --> T --> T;
fun relation T = T --> T --> HOLogic.boolT;

(*a check at stage -200 that makes each occurrence of a constant of names a schematic variable of
  its own, of the type its entry gives at ?t, a written parameter*)
fun placeholders names ts ctxt =
  let
    val next = Unsynchronized.ref 0;
    fun place (t as Const (c, _)) =
          (case AList.lookup (op =) names c of
            SOME (x, typ) =>
              let
                val i = ! next;
                val _ = next := i + 1;
              in Var ((x, i), typ (TVar (("?'t", i), []))) end
          | NONE => t)
      | place t = t;
    val ts' = map (Term.map_aterms place) ts;
  in if ! next = 0 then NONE else SOME (ts', ctxt) end;


(* the term kind: decided by the term of its first argument, compared without types *)

fun same_term (t, u) = Term.map_types (K dummyT) t aconv Term.map_types (K dummyT) u;

(*keys: (term, decided term), a bound variable of the surrounding text written as its index at the
  node's place; default: decided when the first argument contains a schematic variable, in a final
  round*)
fun term_kind heads keys default : Deferred_Node.node_kind =
  let
    fun by_term ({args, ...}: Deferred_Node.node) =
      (case args () of
        a :: _ =>
          (case find_first (fn (k, _) => same_term (k, a)) keys of
            SOME (_, c) => SOME (Deferred_Node.Decide c)
          | NONE => if Term.exists_subterm is_Var a then NONE else SOME Deferred_Node.Wait)
      | [] => SOME Deferred_Node.Wait);
  in
   {active = fn ctxt => Config.get ctxt term_active,
    recognize = fn ctxt => fn t =>
      (count #recognized ctxt; (case t of Const (c, _) => member (op =) heads c | _ => false)),
    examine = fn _ => fn _ => fn node => the_default Deferred_Node.Wait (by_term node),
    examine_final = fn _ => fn _ =>
      map (fn node => the_default (Deferred_Node.Decide default) (by_term node)),
    report = report_by "term",
    decided = K (K [])}
  end;


(* the fixed kind: each head is always decided to its term *)

fun fixed_kind (table: (string * term) list) : Deferred_Node.node_kind =
  let
    fun term_of (Const (c, _)) = AList.lookup (op =) table c
      | term_of _ = NONE;
    fun decide ({head, ...}: Deferred_Node.node) = Deferred_Node.Decide (the (term_of head));
  in
   {active = fn ctxt => Config.get ctxt fixed_active,
    recognize = fn ctxt => fn t => (count #recognized ctxt; is_some (term_of t)),
    examine = fn _ => fn _ => decide,
    examine_final = fn _ => fn _ => map decide,
    report = report_by "fixed",
    decided = K (K [])}
  end;


(* the tagged kind *)

(*the written parameter of the tagged terms*)
val tag_param = TVar (("?'k", 0), []);

(*a check at stage -200 that writes, for each constant of pairs, its written parameter on the term
  of each application of the constant, which it removes*)
fun tags pairs ts ctxt =
  let
    val tagged = Unsynchronized.ref false;
    fun tag_of t =
      (case Type.strip_constraints t of
        Const (c, _) => AList.lookup (op =) pairs c
      | _ => NONE);
    fun tag (f $ t) =
          (case tag_of f of
            SOME T => (tagged := true; Type.constraint T (tag t))
          | NONE => tag f $ tag t)
      | tag (Abs (x, T, b)) = Abs (x, T, tag b)
      | tag t = t;
    val ts' = map tag ts;
  in if ! tagged then SOME (ts', ctxt) else NONE end;


(* a check before the engine that types a position (plan section 0, section 1 item 50) *)

val retype_active = Attrib.setup_config_bool \<^binding>\<open>t11_retype\<close> (K false);

(*under t11_retype, a check at stage -200: the first occurrence in walk order of the constant c
  loses its position constraint, and the TYPE term of that position, wherever it stands among the
  trailing ones, gets the type U => U of its parameter U*)
fun retype c ts ctxt =
  if not (Config.get ctxt retype_active) then NONE
  else
    let
      val found = Unsynchronized.ref NONE;
      fun strip (t as Const ("_type_constraint_", Type ("fun", [U as TVar (xi, _), _])) $
              (u as Const (c', _))) =
            if is_none (! found) andalso c' = c andalso Type_Infer.is_param xi
            then (found := SOME U; u) else t
        | strip (t $ u) = let val t' = strip t in t' $ strip u end
        | strip (Abs (x, T, b)) = Abs (x, T, strip b)
        | strip t = t;
      val ts' = map strip ts;
    in
      ! found |> Option.map (fn U =>
        (map (fn t => if t = Logic.mk_type U then Logic.mk_type (U --> U) else t) ts', ctxt))
    end;

(*the head stands for the element of the tagged type: the kind reads that type with inst, and
  decides the element its table gives for the type's head, the constant written at ?'k; it waits
  while the tagged type has no head.  final_only: its examine always waits, so that it decides
  only in a final round*)
fun tagged_kind name head final_only (table: (string * string) list) : Deferred_Node.node_kind =
  let
    fun decide ({inst, ...}: Deferred_Node.node) =
      (case inst tag_param of
        Type (a, _) =>
          (case AList.lookup (op =) table a of
            SOME c => Deferred_Node.Decide (Const (c, tag_param))
          | NONE => Deferred_Node.Wait)
      | _ => Deferred_Node.Wait);
  in
   {active = fn ctxt => Config.get ctxt tagged_active,
    recognize = fn ctxt => fn t =>
      (count #recognized ctxt; (case t of Const (c, _) => c = head | _ => false)),
    examine = fn _ => fn _ => if final_only then K Deferred_Node.Wait else decide,
    examine_final = fn _ => fn _ => map decide,
    report = report_by name,
    decided = K (K [])}
  end;


(* the e2 kind: round 8's stand-in of concept's rule E2 for \<preceq> (design D 7; MLML
   stage3/legacy_followups/probe2/r8/probes/Probes_R8_Kinds.thy) *)

(*heads: schematic variables; candidates: a term, the written parameter that a check wrote on the
  structure it holds, and its type.  A candidate remains where its type unifies with the node's,
  the structure's type read with inst; decided: the only remaining candidate, or the first
  remaining one if the node's type is an instance of its type; where none remains, the one
  candidate that fits, if exactly one does*)
fun e2_kind heads (candidates: (term * (typ * typ)) list) : Deferred_Node.node_kind =
  let
    fun answer ctxt fits ({inst, typ, ...}: Deferred_Node.node) =
      (case filter (fn (_, (w, P)) => unifies ctxt (inst w --> typ) P) candidates of
        [(t, _)] => Deferred_Node.Decide t
      | (t, (w, P)) :: _ =>
          if Sign.typ_instance (Proof_Context.theory_of ctxt) (inst w --> typ, P)
          then Deferred_Node.Decide t
          else Deferred_Node.Wait
      | [] =>
          (case Option.mapPartial (fn f => the_fitting f (map #1 candidates)) fits of
            SOME t => Deferred_Node.Decide t
          | NONE => Deferred_Node.Wait));
  in
   {active = fn ctxt => Config.get ctxt e2_active,
    recognize = fn ctxt => fn t =>
      (count #recognized ctxt; (case t of Var ((x, _), _) => member (op =) heads x | _ => false)),
    examine = fn ctxt => fn {fits, ...} => answer ctxt (SOME fits),
    examine_final = fn ctxt => fn _ => map (answer ctxt NONE),
    report = report_by "e2",
    decided = K (K [])}
  end;


(* a kind that breaks the guarantee on the typing of the decided application (11.2) *)

(*while the node's type is no instance of refined it answers Refine refined, then Decide decided,
  whose typing is no instance of refined: the reading puts a coercion where ordinary type inference
  reads E(C) without one (the draft's 6.3, point 5)*)
fun refine_then_kind head refined decided : Deferred_Node.node_kind =
  let
    fun answer ctxt ({typ, ...}: Deferred_Node.node) =
      if Sign.typ_instance (Proof_Context.theory_of ctxt) (typ, refined)
      then Deferred_Node.Decide decided
      else Deferred_Node.Refine refined;
  in
   {active = fn ctxt => Config.get ctxt controls_active,
    recognize = fn ctxt => fn t =>
      (count #recognized ctxt; (case t of Const (c, _) => c = head | _ => false)),
    examine = fn ctxt => fn _ => answer ctxt,
    examine_final = fn ctxt => fn _ => map (answer ctxt),
    report = report_by "refine_then",
    decided = K (K [])}
  end;


(* the result kind *)

val result_refine = Attrib.setup_config_bool \<^binding>\<open>t11_result_refine\<close> (K false);

(*table: a type constructor, the term decided where the node's result has it as its head*)
fun result_kind head (table: (string * term) list) : Deferred_Node.node_kind =
  let
    fun decide ctxt T =
      (case T of
        Type ("fun", [_, Type (a, _)]) =>
          (case AList.lookup (op =) table a of
            SOME t =>
              if Config.get ctxt result_refine andalso
                not (Sign.typ_instance (Proof_Context.theory_of ctxt) (T, fastype_of t))
              then Deferred_Node.Refine (fastype_of t)
              else Deferred_Node.Decide t
          | NONE => Deferred_Node.Wait)
      | _ => Deferred_Node.Wait);
  in
   {active = fn ctxt => Config.get ctxt result_active,
    recognize = fn ctxt => fn t =>
      (count #recognized ctxt; (case t of Const (c, _) => c = head | _ => false)),
    examine = fn ctxt => fn _ => fn {typ, ...} => decide ctxt typ,
    examine_final = fn ctxt => fn _ => map (fn {typ, ...} => decide ctxt typ),
    report = report_by "result",
    decided = K (K [])}
  end;

end;
