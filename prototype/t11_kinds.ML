(*  Title:      contrib/coercion/prototype/t11_kinds.ML

Stand-in node kinds for the tests T11 of ai-artifacts/COERCION_PLAN.md (section 13.5), loaded by
Coercion_Prototype_T11.thy after its constants:
  - "field": the field access of dot_syntax, decided by the head of the type of its argument;
  - "learn": the same, with a learning run in its examine_final (the D14 form of dot_syntax);
  - "payload": the field kind on dot_syntax's carrier, whose first argument is the payload;
  - "var": the notation of concept, on placeholder Vars, with Refine and Choose;
  - "term": decided by the term of its first argument.
The test theory says which stand-in is which text.
*)

structure T11_Kinds =
struct

(* counts and switches *)

(*the counts of a test, kept in its context: other evaluations do not touch them*)
type counts =
 {learning_runs: int Unsynchronized.ref,
  examined_in_learning: int Unsynchronized.ref,  (*calls of the var kind inside a learning run*)
  recognized: int Unsynchronized.ref};  (*calls of recognize, of any kind*)

structure Counts = Proof_Data (type T = counts option; fun init _ = NONE);

fun new_counts () : counts =
 {learning_runs = Unsynchronized.ref 0, examined_in_learning = Unsynchronized.ref 0,
  recognized = Unsynchronized.ref 0};

fun count which ctxt =
  (case Counts.get ctxt of
    SOME counts => Unsynchronized.change (which counts) (fn n => n + 1)
  | NONE => ());

val field_active = Attrib.setup_config_bool \<^binding>\<open>t11_field\<close> (K true);
val learn_active = Attrib.setup_config_bool \<^binding>\<open>t11_learn\<close> (K true);
val var_active = Attrib.setup_config_bool \<^binding>\<open>t11_var\<close> (K true);
val term_active = Attrib.setup_config_bool \<^binding>\<open>t11_term\<close> (K true);

(*the Choose of the var kind: "all" (for every undecided node at once, as concept) or "one" (for
  the first one only)*)
val strategy = Attrib.setup_config_string \<^binding>\<open>t11_strategy\<close> (K "all");

(*the examine_final of the learn kind makes its learning run on all its nodes, and decides each by
  the type learnt (as dot_syntax's, 11.8), instead of only for the nodes their types leave
  undecided*)
val learn_always = Attrib.setup_config_bool \<^binding>\<open>t11_learn_always\<close> (K false);

(*the var kind answers Refine also when T is already an instance of the generalization, as an
  examine by anti-unification may (11.8)*)
val refine_again = Attrib.setup_config_bool \<^binding>\<open>t11_refine_again\<close> (K false);

(*the context of a learning run*)
structure Learning = Proof_Data (type T = bool; fun init _ = false);


(* types *)

(*with the sorts of a class operation*)
fun const name = Const (name, Consts.the_constraint (Sign.consts_of \<^theory>) name);

(*a candidate of type P fits T: they unify, the type variables of T that are no parameters fixed*)
fun fits ctxt T P =
  let
    val T' =
      T |> Term.map_atyps (fn U as TVar (xi as (x, i), S) =>
          if Type_Infer.is_param xi then U else TFree ("'_rigid_" ^ x ^ string_of_int i, S)
        | U => U);
    val maxidx = Term.maxidx_of_typ T';
    val P' = Logic.incr_tvar (maxidx + 1) P;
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

fun is_wait Node_Kinds.Wait = true
  | is_wait _ = false;

(*the names of constants and schematic variables in t, without markup*)
fun names t =
  Term.fold_aterms (fn Const (c, _) => cons (Long_Name.base_name c)
    | Var (xi, _) => cons (Term.string_of_vname xi) | _ => I) t [] |> rev |> space_implode " ";

fun report_by name _ reason (nodes: Node_Kinds.node list) =
  error ("T11 kind " ^ name ^ ": " ^
    (case reason of
      Node_Kinds.Undecided => "not decided"
    | Node_Kinds.Legacy => "read by stock's inference; set coercion_prototype"
    | Node_Kinds.Clash ts => "the chosen terms conflict: " ^ commas (map names ts)) ^
    ": " ^ commas (map (names o #head) nodes));


(* the field kinds: a head stands for "x.f"; the table gives the term of f for each type of the
   object (the domain of the term's type) *)

fun field_decide ctxt fields field T =
  (case T of
    Type ("fun", [O as Type (a, _), _]) =>
      (case filter (fn (f, t) => f = field andalso
          (case domain_type (fastype_of t) of Type (b, _) => a = b | _ => false)) fields of
        [(_, t)] =>
          if fits ctxt O (domain_type (fastype_of t)) then Node_Kinds.Decide t
          else Node_Kinds.Wait
      | _ => Node_Kinds.Wait)
  | _ => Node_Kinds.Wait);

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
        else map (K Node_Kinds.Wait) nodes
    | NONE => map (K Node_Kinds.Wait) nodes)
  end;

fun field_kind name active learning heads fields : Node_Kinds.node_kind =
  let
    fun examine ctxt (_: {rigid: indexname -> bool}) ({head, typ, ...}: Node_Kinds.node) =
      field_decide ctxt fields (the (field_of heads head)) typ;
  in
   {active = fn ctxt => Config.get ctxt active andalso not (learning andalso Learning.get ctxt),
    recognize = fn ctxt => fn t => (count #recognized ctxt; is_some (field_of heads t)),
    examine = examine,
    examine_final = fn ctxt => fn {rigid, batch} => fn nodes =>
      let val by_type = map (examine ctxt {rigid = rigid}) nodes in
        if learning andalso Config.get ctxt learn_always then learn ctxt fields heads batch nodes
        else if not learning orelse not (exists is_wait by_type) then by_type
        else
          map2 (fn d => fn d' => if is_wait d then d' else d) by_type
            (learn ctxt fields heads batch nodes)
      end,
    report = report_by name}
  end;

(*dot_syntax's carrier with its payload (11.8): pdot pl x stands for x.f; the decided term does
  not use the payload (11.2)*)
fun payload_kind name fields field : Node_Kinds.node_kind =
  let
    fun decide ctxt T =
      (case T of
        Type ("fun", [_, T']) =>
          (case field_decide ctxt fields field T' of
            Node_Kinds.Decide t => Node_Kinds.Decide (Abs ("pl", TVar (("'n", 0), []), t))
          | d => d)
      | _ => Node_Kinds.Wait);
  in
   {active = fn ctxt => Config.get ctxt field_active,
    recognize = fn ctxt => fn t =>
      (count #recognized ctxt; (case t of Const (c, _) => c = name | _ => false)),
    examine = fn ctxt => fn _ => fn {typ, ...} => decide ctxt typ,
    examine_final = fn ctxt => fn _ => map (fn {typ, ...} => decide ctxt typ),
    report = report_by "payload"}
  end;


(* the var kind: a placeholder Var stands for a notation; the table gives its candidates in their
   order *)

fun var_candidates table (Var ((x, _), _)) = AList.lookup (op =) table x
  | var_candidates _ _ = NONE;

fun var_count ctxt = if Learning.get ctxt then count #examined_in_learning ctxt else ();

(*Decide: one candidate fits; Refine: several fit, and T is no instance of the generalization of
  their types (always, under t11_refine_again); else Wait*)
fun var_decide ctxt cands T =
  (case filter (fn c => fits ctxt T (fastype_of c)) cands of
    [c] => Node_Kinds.Decide c
  | [] => Node_Kinds.Wait
  | cs =>
      let val P = lgg (map fastype_of cs) in
        if not (Config.get ctxt refine_again) andalso
          Sign.typ_instance (Proof_Context.theory_of ctxt) (T, P)
        then Node_Kinds.Wait
        else Node_Kinds.Refine P
      end);

fun var_kind table : Node_Kinds.node_kind =
  let
    fun cands t = the (var_candidates table t);
    fun decide_only (d as Node_Kinds.Decide _) = d
      | decide_only _ = Node_Kinds.Wait;
    fun first ctxt ({head, typ, ...}: Node_Kinds.node) =
      (case find_first (fn c => fits ctxt typ (fastype_of c)) (cands head) of
        SOME c => Node_Kinds.Choose c
      | NONE => Node_Kinds.Wait);
  in
   {active = fn ctxt => Config.get ctxt var_active,
    recognize = fn ctxt => fn t => (count #recognized ctxt; is_some (var_candidates table t)),
    examine = fn ctxt => fn _ => fn {head, typ, ...} =>
      (var_count ctxt; var_decide ctxt (cands head) typ),
    examine_final = fn ctxt => fn _ => fn nodes =>
      let
        val _ = var_count ctxt;
        val by_type = map (fn {head, typ, ...} => var_decide ctxt (cands head) typ) nodes;
      in
        if exists (fn Node_Kinds.Decide _ => true | _ => false) by_type then map decide_only by_type
        else if Config.get ctxt strategy = "one" then
          (case chop_prefix (is_wait o first ctxt) nodes of
            (waits, n :: ns) =>
              map (K Node_Kinds.Wait) waits @ first ctxt n :: map (K Node_Kinds.Wait) ns
          | (waits, []) => map (K Node_Kinds.Wait) waits)
        else map (first ctxt) nodes
      end,
    report = report_by "var"}
  end;

(*concept's step at stage -200, in miniature: each occurrence of a constant of names becomes a
  placeholder of its own, of type ?t => ?t => ?t*)
fun placeholders names ts ctxt =
  let
    val next = Unsynchronized.ref 0;
    fun place (t as Const (c, _)) =
          (case AList.lookup (op =) names c of
            SOME x =>
              let
                val i = ! next;
                val _ = next := i + 1;
                val T = TVar (("?'t", i), []);
              in Var ((x, i), T --> T --> T) end
          | NONE => t)
      | place t = t;
    val ts' = map (Term.map_aterms place) ts;
  in if ! next = 0 then NONE else SOME (ts', ctxt) end;


(* the term kind: decided by the term of its first argument, compared without types *)

fun same_term (t, u) = Term.map_types (K dummyT) t aconv Term.map_types (K dummyT) u;

(*keys: (term, decided term); default: chosen when the first argument contains a placeholder of
  the var kind, in a final round*)
fun term_kind heads keys default : Node_Kinds.node_kind =
  let
    fun by_term ({args, ...}: Node_Kinds.node) =
      (case args () of
        a :: _ =>
          (case find_first (fn (k, _) => same_term (k, a)) keys of
            SOME (_, c) => SOME (Node_Kinds.Decide c)
          | NONE => if Term.exists_subterm is_Var a then NONE else SOME Node_Kinds.Wait)
      | [] => SOME Node_Kinds.Wait);
  in
   {active = fn ctxt => Config.get ctxt term_active,
    recognize = fn ctxt => fn t =>
      (count #recognized ctxt; (case t of Const (c, _) => member (op =) heads c | _ => false)),
    examine = fn _ => fn _ => fn node => the_default Node_Kinds.Wait (by_term node),
    examine_final = fn _ => fn _ =>
      map (fn node => the_default (Node_Kinds.Choose default) (by_term node)),
    report = report_by "term"}
  end;

end;
