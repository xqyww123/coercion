theory Coercion_Prototype_T14_Counts
  imports Coercion_Prototype_Order Coercion_Prototype_T11
begin

text \<open>T14 (a) of the plan: the operation counts of the incremental solver per subtype constraint
  do not grow with the size of the text.  For the families of 13.4, the count per subtype
  constraint generated at N = 1000 is at most 1.2 times the one at N = 100, for every count but
  those that \<open>exempt\<close> lists with their reasons.  The families whose first-use passes each read
  the whole batch (17, 17p, 18p) run at N = 30 and 300; for them the work of the passes beside
  their unifications and forced steps is bounded per insertion point read.  Family 26, whose
  solver creates N * N parameters, runs at N = 30 and 300, and every count is bounded per subtype
  constraint generated and parameter created.
  Some families must reach a count, so that they do the work they are there for: family 12 at
  least N - 2 constraints that enter against the order, family 14 at least N constraints that a
  merge enters into the order, family 15 at least N steps of sweeps of waiting parts, families 16,
  20, 21, 22 and 27 to 31 at least N first-use types taken, families 17 and 17p at least N
  first-use passes, family 26 at least N * N parameters created, family 8j at least 2 first-use
  passes and 2 N first-use types taken.
  In every family no first-use pass reaches the limit on created parameters, and no parameter
  that gives no type has a head when its pass ends.
  Family 8 (deferred nodes, with the stand-in kinds of \<open>Coercion_Prototype_T11\<close>) also counts
  the learning runs, and must have the copies, final rounds and learning runs that 13.4 names.
  The families of first use (8j, 16 to 25 and 27 to 31) run last, and only with the switch on.  All
  counts are compared with \<open>counts_t14a.txt\<close>, and with the switch
  \<open>Coercion_Inference.first_use\<close> on with \<open>counts_t14a.first_use.txt\<close>.  The terms
  are built in ML.  A text that takes longer than a minute fails, and the families after it are
  not run.\<close>

text \<open>The node kinds are active only for family 8.\<close>

declare [[t11_field = false, t11_learn = false, t11_var = false, t11_term = false, t11_fixed = false,
  t11_tagged = false]]

text \<open>Family 14: \<open>ibox\<close> has no map function and no coercion, so that a parameter below
  \<open>?a ibox\<close> gets this head by a forced step, and the arguments are merged.\<close>

typedecl 'a ibox

consts
  rel :: "'a ibox \<Rightarrow> 'a \<Rightarrow> bool"

text \<open>Family 8a: a chain of field accesses on \<open>'a lnk\<close>, with a kind of its own:
  \<open>x1 = q.nxt \<and> x2 = x1.nxt \<and> \<dots> \<and> on_real xN.lval\<close>.  Each link is a conjunct of its own: in a
  nested chain every object is the operand of a carrier, an equation, so the chain would generate
  almost no subtype constraint.  No coercion leads into or out of \<open>lnk\<close>, so that forced steps
  type each object once the link before it is decided, and each link is decided at a fixpoint.
  Family 8g nests: \<open>wrap\<close> gives every object the type \<open>nat lnk\<close>, so that all its nodes are
  decided at the first fixpoint, outer first, and each decision's marking passes the decided nodes
  around it (11.4).\<close>

typedecl 'a lnk

consts
  nxt :: "'a lnk \<Rightarrow> 'a lnk"
  lval :: "'a lnk \<Rightarrow> 'a"
  dot_nxt :: "'a \<Rightarrow> 'b"
  dot_lval :: "'a \<Rightarrow> 'b"
  wrap :: "'a \<Rightarrow> nat lnk"

declare [[coercion_args dot_nxt -]] [[coercion_args dot_lval -]]

setup \<open>fn thy =>
  let fun const c = Const (c, Sign.the_const_type thy c) in
    Context.theory_map
      (Deferred_Node.add_node_kind "chain"
        (T11_Kinds.field_kind "chain" T11_Kinds.field_active false
          [(\<^const_name>\<open>dot_nxt\<close>, "nxt"), (\<^const_name>\<open>dot_lval\<close>, "lval")]
          [("nxt", const \<^const_name>\<open>nxt\<close>), ("lval", const \<^const_name>\<open>lval\<close>)])) thy
  end\<close>

text \<open>Family 12 (on the stand-ins of \<open>Coercion_Prototype_Order\<close>): the type of each level
  of the text goes through a parameter between two types of head \<open>vbox\<close>.  The first round
  gives every such parameter the head; the two constraints that this yields at a level join the
  parameters of the level below to those of the level above, and the second of them enters
  against the order.\<close>

text \<open>Family 7: two forests of views between heads with two type arguments, of 10 and of 100
  heads; head \<open>i > 0\<close> has the parent \<open>(i - 1) div 3\<close>, and its view keeps the arguments,
  instantiates one, or drops one.\<close>

setup \<open>
let
  val a = TFree ("'a", \<^sort>\<open>type\<close>) and b = TFree ("'b", \<^sort>\<open>type\<close>);
  fun head forest i = forest ^ "_" ^ string_of_int i;
  fun declare forest k thy =
    let
      fun typedecl i =
        snd o Typedecl.typedecl_global {final = true}
          (Binding.name (head forest i), [("'a", \<^sort>\<open>type\<close>), ("'b", \<^sort>\<open>type\<close>)], NoSyn);
      val thy' = fold typedecl (0 upto k - 1) thy;
      fun T i Ts = Type (Sign.full_name thy' (Binding.name (head forest i)), Ts);
      fun view i thy =
        let
          val p = (i - 1) div 3;
          val target =
            (case i mod 3 of
              0 => T p [a, b]
            | 1 => T p [\<^typ>\<open>nat\<close>, b]
            | _ => T p [a, \<^typ>\<open>nat\<close>]);
          val (c, thy') =
            Sign.declare_const_global
              ((Binding.name ("v" ^ head forest i), T i [a, b] --> target), NoSyn) thy;
        in Context.theory_map (Subtyping.add_coercion c) thy' end;
      val (_, thy'') =
        Sign.declare_const_global
          ((Binding.name ("on_" ^ forest), T 0 [a, b] --> HOLogic.boolT), NoSyn) thy';
    in fold view (1 upto k - 1) thy'' end;
in declare "fa" 10 #> declare "fb" 100 end
\<close>

text \<open>Family 19: stand-ins of \<open>cell\<close>, \<open>row\<close> and \<open>row_of\<close> of \<open>Coercion_Loss\<close>, which this theory
  does not import, so that the other families keep their context.  The coercion out of \<open>cell\<close>
  keeps F5 from giving the instances of \<open>=\<close> the head \<open>cell\<close>.\<close>

typedecl 'a cell
typedecl 'a row

consts
  row_of :: "'a cell \<Rightarrow> 'a row"

declare [[coercion row_of]]

text \<open>Families 29 and 30: a position whose type has one type parameter at two places.\<close>

consts
  pair_then :: "'a \<times> 'a \<Rightarrow> 'a \<Rightarrow> bool"
  then_pair :: "'a \<Rightarrow> 'a \<times> 'a \<Rightarrow> bool"

text \<open>Family 31: \<open>par\<close> stands for a predicate whose sort excludes \<open>real\<close>.\<close>

consts par :: "'a::semiring_parity \<Rightarrow> bool"

ML \<open>
structure T14_Families =
struct

fun const c = Const (c, dummyT);
fun conjs ts = foldr1 (fn (t, u) => const \<^const_name>\<open>HOL.conj\<close> $ t $ u) ts;
fun var x k T = Free (x ^ string_of_int k, T);
fun nat_int k = if k mod 2 = 0 then \<^typ>\<open>int\<close> else \<^typ>\<open>nat\<close>;
fun mixed k = nth [\<^typ>\<open>nat\<close>, \<^typ>\<open>int\<close>, \<^typ>\<open>real\<close>] (k mod 3);
val on_real = const \<^const_name>\<open>on_real\<close>;
val pint = const \<^const_name>\<open>pint\<close>;
fun eq t u = const \<^const_name>\<open>HOL.eq\<close> $ t $ u;
fun le t u = const \<^const_name>\<open>less_eq\<close> $ t $ u;
fun plus t u = const \<^const_name>\<open>plus\<close> $ t $ u;
val real = \<^typ>\<open>real\<close> and nat = \<^typ>\<open>nat\<close>;
fun upto1 n = 1 upto n;
fun mk_pair t u = const \<^const_name>\<open>Pair\<close> $ t $ u;

(*family 12: the type of t goes through a parameter between two types of head vbox*)
fun through_box t =
  const \<^const_name>\<open>un_vbox\<close> $
    (const \<^const_name>\<open>id\<close> $ (const \<^const_name>\<open>mk_vbox\<close> $ t));

(*a term of family 7 on a forest of k heads: at each conjunct a variable whose head is a leaf,
  under the constant of the root*)
fun forest ctxt name k =
  let
    val thy = Proof_Context.theory_of ctxt;
    fun T i = Type (Sign.intern_type thy (name ^ "_" ^ string_of_int i),
      [\<^typ>\<open>nat\<close>, \<^typ>\<open>int\<close>]);
    val on_root = const (Sign.intern_const thy ("on_" ^ name));
    fun conjunct j i = on_root $ (const \<^const_name>\<open>id\<close> $ var "v" j (T i));
    val leaves = filter (fn i => 3 * i + 1 >= k) (0 upto k - 1);
  in fn n => conjs (map (fn j => conjunct j (nth leaves (j mod length leaves))) (upto1 n)) end;

(*the left-associated sum of f 1, ..., f n*)
fun left_sum f n = fold (fn k => fn t => plus t (f k)) (2 upto n) (f 1);

(*the left-associated sum of f 1, ..., f n and r :: real, under on_real*)
fun sum_of f n = on_real $ plus (left_sum f n) (Free ("r", real));

(*family 3's term; also the end of family 15*)
val sum = sum_of (fn k => var "a" k (nat_int k));

fun families ctxt =
 [("1 unrelated conjuncts", fn n => conjs (map (fn k => on_real $ var "n" k nat) (upto1 n))),
  ("2 one undeclared variable shared",
    fn n => conjs (map (fn k => on_real $ plus (Free ("x", dummyT)) (var "n" k nat)) (upto1 n))),
  ("3 a left-associated sum, the largest type last", sum),
  ("4 a list literal",
    fn n => fold_rev (fn k => fn t => const \<^const_name>\<open>Cons\<close> $ var "a" k (mixed k) $ t)
      (upto1 n) (const \<^const_name>\<open>Nil\<close>)),
  ("5 nested conditionals",
    fn n => fold_rev (fn k => fn t =>
        const \<^const_name>\<open>If\<close> $ var "b" k \<^typ>\<open>bool\<close> $ var "a" k (nat_int k) $ t)
      (upto1 n) (Free ("r", real))),
  ("6 a chain of undeclared variables",
    fn n => conjs (map (fn k => le (var "x" k dummyT) (var "x" (k + 1) dummyT)) (upto1 (n - 1)) @
      [le (var "x" n dummyT) (Free ("m", nat)), on_real $ var "x" 1 dummyT])),
  ("7a views, a forest of 10 heads", forest ctxt "fa" 10),
  ("7b views, a forest of 100 heads", forest ctxt "fb" 100),
  ("9 one region shared by the selected parameters",
    fn n => conjs (map (fn k => eq (Free ("y", dummyT)) (var "c" k \<^typ>\<open>small\<close>)) (upto1 n) @
      [const \<^const_name>\<open>on_other\<close> $ Free ("y", dummyT)])),
  ("10 one written type, many times",
    fn n => conjs (map (fn k => le (Type.constraint real (Free ("x", dummyT))) (var "n" k nat))
      (upto1 n))),
  ("11 a conflicting round",
    fn n =>
      let
        val r = TFree ("'r", \<^sort>\<open>type\<close>);
        fun A k = var "A" k (Type (\<^type_name>\<open>mdl\<close>,
          [r, TFree (if k mod 2 = 0 then "'w" else "'v", \<^sort>\<open>type\<close>)]));
      in conjs (map (fn k => eq (Free ("M", dummyT)) (A k)) (upto1 n)) end),
  ("12a a chain that the first round links, the outer link created first",
    fn n => on_real $ fold (K through_box) (upto1 n) (Free ("n0", nat))),
  ("12b a chain that the first round links, the inner link created first",
    fn n =>
      let
        fun level k t =
          if k > n then on_real $ t
          else
            const \<^const_name>\<open>feed\<close> $ through_box t $
              Abs ("z", dummyT, level (k + 1) (Bound 0));
      in level 1 (Free ("n0", nat)) end),
  ("13 one region shared along a chain",
    fn n => le (fold (fn _ => fn t => plus t (const \<^const_name>\<open>one_class.one\<close>)) (2 upto n)
      (const \<^const_name>\<open>one_class.one\<close>) |> (fn t => plus t (Free ("i", \<^typ>\<open>int\<close>))))
      (Free ("r", real))),
  ("14 merges into one class",
    fn n => conjs (map (fn k => const \<^const_name>\<open>rel\<close> $ Free ("G", dummyT) $
        (const \<^const_name>\<open>id\<close> $ var "x" k real)) (upto1 n) @
      [on_real $ Free ("n0", nat)])),
  ("15 waiting operators",
    fn n => conjs (map (fn k => on_real $ (var "f" k dummyT $ var "n" k nat)) (upto1 n) @ [sum n])),
  (*each level of the pair gets a copy of the type of the levels inside it: the solver creates
    about N * N parameters, and so does a first-use pass*)
  ("26 a nested pair of N typed components and a coercion, equal to an untyped variable",
    fn n =>
      eq (Free ("p", dummyT))
        (fold_rev (fn k => fn t => mk_pair (var "n" k nat) t) (upto1 n)
          (on_real $ Free ("n0", nat))))];

(*family 8: the D14 form (\<lambda>t. t.xpos) (mk k)*)
fun d14 k =
  Abs ("t", dummyT, const \<^const_name>\<open>ldot_xpos\<close> $ Bound 0) $
    (const \<^const_name>\<open>mk\<close> $ var "k" k \<^typ>\<open>int\<close>);

(*family 8: deferred nodes*)
fun node_families ctxt =
  let
    val int = \<^typ>\<open>int\<close>;
    val grp = Type (\<^type_name>\<open>grp\<close>, [TFree ("'a", \<^sort>\<open>type\<close>)]);
  in
   [("8a a chain of depth N",
      fn n =>
        let
          fun x k =
            if k = 0 then Free ("q", Type (\<^type_name>\<open>lnk\<close>, [nat])) else var "x" k dummyT;
          fun link k = eq (x k) (const \<^const_name>\<open>dot_nxt\<close> $ x (k - 1));
        in conjs (map link (upto1 n) @ [on_real $ (const \<^const_name>\<open>dot_lval\<close> $ x n)]) end),
    (*?vone = Gn of T11: the var kind decides it on the solved copy*)
    ("8b N independent groups, each needing a final round",
      fn n => conjs (map (fn k =>
          eq (Var (("vone", k), dummyT)) (var "g" k (Type (\<^type_name>\<open>grp\<close>, [nat]))))
        (upto1 n) @ [on_real $ Free ("n0", nat)])),
    ("8c N unrelated D14 forms, coercions elsewhere",
      fn n => conjs (map (fn k => on_real $ plus (d14 k) (var "n" k nat)) (upto1 n))),
    ("8d N field accesses whose object is in the part of their result",
      fn n => conjs (map (fn k =>
        const \<^const_name>\<open>Ball\<close> $ var "S" k (HOLogic.mk_setT grp) $
          Abs ("H", dummyT, HOLogic.mk_not
            (eq (const \<^const_name>\<open>dot_parent\<close> $ Bound 0) (Bound 0)))) (upto1 n))),
    ("8e N D14 forms that need no coercion",
      fn n => conjs (map (fn k => eq (d14 k) (var "i" k int)) (upto1 n))),
    ("8f N D14 forms whose only coercions come from the learnt decisions",
      fn n => conjs (map (fn k => on_real $ plus (d14 k) (var "r" k real)) (upto1 n))),
    ("8g N nested field accesses, all decided at the first fixpoint, outer first",
      fn n =>
        let fun level t = const \<^const_name>\<open>dot_lval\<close> $ (const \<^const_name>\<open>wrap\<close> $ t) in
          conjs ((on_real $ fold (K level) (upto1 n) (Free ("n0", nat))) ::
            map (fn k => on_real $ var "n" k nat) (upto1 n))
        end)]
  end;

(*8c and 8f with the learn kind making its learning run every time, as dot_syntax's
  examine_final (11.8)*)
fun learning_variants ctxt =
  let val family = the o AList.lookup (op =) (node_families ctxt) in
   [("8h = 8c, the learn kind learning every time",
      family "8c N unrelated D14 forms, coercions elsewhere"),
    ("8i = 8f, the learn kind learning every time",
      family "8f N D14 forms whose only coercions come from the learnt decisions")]
  end;

(*the families of first use (13.5), without and with deferred nodes; each text needs a coercion,
  so that the solver runs*)
val first_use_families =
 [(*family 3's sum of untyped variables: C0 takes their first-use type real one after another,
    and the test of each walks the instances of plus above it*)
  ("16 untyped variables that take their first-use types, sharing one region",
    fn n => conjs [sum_of (fn k => var "a" k dummyT) n, on_real $ Free ("n0", nat)]),
  (*first use gives each variable real, where int is expected of it*)
  ("17 untyped variables whose first-use types are not taken",
    fn n => conjs (maps (fn k => [on_real $ var "x" k dummyT, pint $ var "x" k dummyT])
      (upto1 n))),
  (*as 17, the first use at a position with a type parameter*)
  ("17p untyped variables whose first-use types are not taken, first used at a parameter position",
    fn n => conjs (maps (fn k =>
        [eq (var "x" k dummyT) (Free ("r", real)), pint $ var "x" k dummyT]) (upto1 n))),
  ("18p as 17p, in turn with variables whose first-use types are taken",
    fn n => conjs (maps (fn k =>
        if k mod 2 = 1 then [eq (var "y" k dummyT) (Free ("r", real))]
        else [eq (var "x" k dummyT) (Free ("r", real)), pint $ var "x" k dummyT])
      (upto1 n))),
  (*C0 gives y the type real cell: the parameter of cell gets its head by the forced steps*)
  ("19 an untyped variable's inner parameter under N headed bounds",
    fn n =>
      let val T = Type (\<^type_name>\<open>cell\<close>, [real]) in
        conjs (map (fn k => eq (Free ("y", dummyT)) (var "c" k T)) (upto1 n) @
          [on_real $ Free ("n0", nat)])
      end),
  (*The written type gives all applications one domain. Each step tests that domain
    before the next variable gets its first-use type.*)
  ("20 one parameter shared by N C0 steps",
    fn n =>
      let
        val pred = Free ("f", dummyT);
        val typed = Type.constraint (dummyT --> \<^typ>\<open>bool\<close>) pred;
        fun arg k = var "x" k dummyT;
        fun app k = (if k = 1 then typed else pred) $ arg k;
      in
        conjs (map (fn k => on_real $ arg k) (upto1 n) @ map app (upto1 n) @
          [on_real $ Free ("n0", nat)])
      end),
  (*no instance of plus has a direct typed lower bound*)
  ("21 = 16, every summand under id",
    fn n =>
      conjs [sum_of (fn k => const \<^const_name>\<open>id\<close> $ var "a" k dummyT) n,
        on_real $ Free ("n0", nat)]),
  (*as 16, without a typed upper bound*)
  ("22 untyped variables whose sum is compared with r :: real",
    fn n =>
      conjs [le (left_sum (fn k => var "a" k dummyT) n) (Free ("r", real)),
        on_real $ Free ("n0", nat)]),
  (*the pass raises the element type once, at the last element*)
  ("23 a list of N typed elements, the last one real, equal to an untyped variable",
    fn n =>
      eq (Free ("xs", dummyT))
        (fold_rev (fn k => fn t =>
            const \<^const_name>\<open>Cons\<close> $ (if k = n then Free ("r", real) else var "n" k nat) $ t)
          (upto1 n) (const \<^const_name>\<open>Nil\<close>))),
  ("24 a set of N typed elements, the last one real, equal to an untyped variable",
    fn n =>
      eq (Free ("S", dummyT))
        (fold_rev (fn k => fn t =>
            const \<^const_name>\<open>insert\<close> $ (if k = n then Free ("r", real) else var "n" k nat) $ t)
          (upto1 n) (const \<^const_name>\<open>bot\<close>))),
  ("25 a chain of N if, the last branch real, equal to an untyped variable",
    fn n =>
      eq (Free ("y", dummyT))
        (fold_rev (fn k => fn t =>
            const \<^const_name>\<open>If\<close> $ Free ("bb", \<^typ>\<open>bool\<close>) $ var "n" k nat $ t)
          (upto1 n) (Free ("r", real)))),
  ("27 N untyped variables sharing one parameter with a sort, beside a coercion",
    fn n =>
      conjs
       [eq (fold (fn k => fn t => const \<^const_name>\<open>times\<close> $ t $ var "x" k dummyT) (2 upto n)
          (var "x" 1 dummyT)) (Free ("y", dummyT)),
        on_real $ Free ("n0", nat)]),
  ("28 N untyped variables, each equal to a sum whose type is raised",
    fn n => conjs (map (fn k => eq (var "y" k dummyT) (plus (Free ("n0", nat)) (Free ("r", real))))
      (upto1 n))),
  (*the parts of the pair are related to the parameter one at a time: the head that n_k gives
    is raised by r, and x_k follows it*)
  ("29 a pair of a typed and an untyped component at a parameter that stands at two places",
    fn n => conjs (map (fn k =>
        const \<^const_name>\<open>pair_then\<close> $ mk_pair (var "n" k nat) (var "x" k dummyT) $
          Free ("r", real)) (upto1 n))),
  (*the head that n_k gave is raised by the first component, and x_k is linked to it*)
  ("30 as 29, the parameter with a head from an earlier operand",
    fn n => conjs (map (fn k =>
        const \<^const_name>\<open>then_pair\<close> $ var "n" k nat $
          mk_pair (Free ("r", real)) (var "x" k dummyT)) (upto1 n))),
  (*w_k is marked at the fixed position of on_real, and n0 \<le> w_k meets the mark*)
  ("31 untyped variables that give no type, beside first uses that are taken",
    fn n => conjs (maps (fn k =>
        [const \<^const_name>\<open>par\<close> $ var "w" k dummyT, on_real $ var "w" k dummyT,
         le (Free ("n0", nat)) (var "w" k dummyT),
         eq (var "y" k dummyT) (plus (Free ("n0", nat)) (Free ("r", real)))]) (upto1 n)))];

(*8e's D14 forms, each compared with an untyped variable, which waits for the node*)
val first_use_node_families =
 [("8j N D14 forms, each compared with an untyped variable",
    fn n => conjs (maps (fn k => [le (d14 k) (var "n" k dummyT), on_real $ var "n" k dummyT])
      (upto1 n)))];

(*the counts of the incremental solver on a text; a text that takes longer than the limit fails*)
val limit = Time.fromSeconds 60;
fun counts ctxt t =
  Exn.result (Timeout.apply limit (Coercion_Inference.infer_operation_counts
    (ctxt |> Config.put Coercion_Inference.solver "fast"
      |> Config.put Coercion_Inference.check_mode "none"))) [t];

(*the same, the node kinds active, with the learning runs (none when the solver does not run)*)
fun node_counts ctxt t =
  let
    val learnt as {learning_runs, ...} = T11_Kinds.new_counts ();
    val ctxt' =
      ctxt |> T11_Kinds.Counts.put (SOME learnt)
      |> fold (fn c => Config.put c true)
        [T11_Kinds.field_active, T11_Kinds.learn_active, T11_Kinds.var_active,
         T11_Kinds.term_active];
  in Exn.map_res (fn cs => cs @ [("learning runs", ! learning_runs)]) (counts ctxt' t) end;

val denominator = "subtype constraints generated";
val created = "parameters created";
val points_read = "insertion points read by first-use passes";

(*the work of the first-use passes beside their unifications and forced steps*)
val pass_work =
  ["applications entered or left by first-use passes",
   "table entries examined by first-use passes", "type nodes read by first-use passes",
   "parameters created by first-use passes"];

(*the counts that are none in every family*)
val none =
  ["points at which a first-use pass reached the limit on created parameters",
   "parameters marked as giving no type that have a head after a first-use pass"];

(*the families in which C0 runs the first-use pass again for each variable whose first-use type
  it does not take, each pass reading the whole batch*)
fun rereads family = exists (fn prefix => String.isPrefix prefix family) ["17 ", "17p ", "18p "];

(*what grows with the number of passes, and is bounded per insertion point read: the work of the
  passes and the type nodes they read; in family 18p also the work of C0's trial, which after
  each pass imposes again the first-use types taken before the variable it rejects*)
val trial_work =
  ["updates of the occurrence index", "constraints and obligations the worklist rule looks at",
   "counter, flag, property and mark updates", "heads looked at",
   "constraints and obligations touched by applying a log", "first-use types tested",
   "parameters visited for C0's tests"];
fun per_pass family key =
  rereads family andalso
    (member (op =) ("type nodes normalized" :: pass_work) key orelse
      String.isPrefix "18p " family andalso member (op =) trial_work key);

(*family 26: the solver creates a copy of the inner type at each level of the pair, and its
  counts are bounded per constraint generated and parameter created*)
fun copies family = String.isPrefix "26 " family;

(*the exceptions that P11 of the plan states: in a round whose combined assignment clashes, every
  single trial assigns the parameter of the variable without a written type again, and looks at
  each of its constraints (family 11); the points that the passes of rereads read*)
fun exempt family key =
  String.isPrefix "11 " family andalso
    member (op =)
      ["updates of the occurrence index", "constraints and obligations the worklist rule looks at"]
      key orelse
  rereads family andalso key = points_read;

(*the two sizes of a family: smaller ones where the passes reread the batch, and where the
  parameters grow with N * N*)
fun sizes family = if rereads family orelse copies family then (30, 300) else (100, 1000);

(*a count that a family must reach, so that it does the work it is there for: a first-use type
  for each variable, a pass for each variable, a pass after the variables stop waiting, a copy
  of the inner type at each level*)
val minimums =
 [("12", "constraints that enter against the order", fn n => n - 2),
  ("14", "constraints a merge enters into the order", I),
  ("15", "steps of sweeps of waiting parts", I),
  ("16 ", "first-use types taken", I),
  ("17 ", "first-use passes", I),
  ("17p ", "first-use passes", I),
  ("18p ", "first-use passes", fn n => n div 2),
  ("19 ", "first-use types taken", K 1),
  ("20 ", "first-use types taken", I),
  ("21 ", "first-use types taken", I),
  ("22 ", "first-use types taken", I),
  ("23 ", "first-use types taken", K 1),
  ("24 ", "first-use types taken", K 1),
  ("25 ", "first-use types taken", K 1),
  ("26 ", created, fn n => n * n),
  ("27 ", "first-use types taken", I),
  ("28 ", "first-use types taken", I),
  ("29 ", "first-use types taken", I),
  ("30 ", "first-use types taken", I),
  ("31 ", "first-use types taken", I),
  ("8j", "first-use passes", K 2),
  ("8j", "first-use types taken", fn n => 2 * n)];

(*family 8: the counts that 13.4 names (NONE: none, the solver does not run)*)
val exactly =
 [("8a", "final rounds", SOME 0),
  ("8b", "copies solved for final rounds", SOME 1),
  ("8c", "final rounds", SOME 1), ("8c", "learning runs", SOME 1),
  ("8d", "final rounds", SOME 1),
  ("8e", denominator, NONE), ("8e", "final rounds", SOME 1), ("8e", "learning runs", SOME 1),
  ("8f", "final rounds", SOME 2), ("8f", "learning runs", SOME 1),
  ("8g", "final rounds", SOME 0),
  ("8h", "final rounds", SOME 1), ("8h", "learning runs", SOME 2),
  ("8i", "final rounds", SOME 2), ("8i", "learning runs", SOME 2)];

(*the failures of one family*)
fun compare name (Exn.Res small, Exn.Res large) =
      let
        val lookup = AList.lookup (op =);
        fun get counts key = the (lookup counts key);
        val (n, n') = sizes name;
        val at = [(n, small), (n', large)];
        val few =
          minimums |> maps (fn (prefix, key, least) =>
            if String.isPrefix prefix name then
              at |> map_filter (fn (n, counts) =>
                if get counts key >= least n then NONE
                else
                  SOME ("family " ^ name ^ ": " ^ string_of_int (get counts key) ^ " " ^ key ^
                    " at N = " ^ string_of_int n))
            else []);
        fun shown k = (case k of SOME k => string_of_int k | NONE => "none");
        val other =
          exactly |> maps (fn (prefix, key, expected) =>
            if String.isPrefix prefix name then
              at |> map_filter (fn (n, counts) =>
                if lookup counts key = expected then NONE
                else
                  SOME ("family " ^ name ^ ": " ^ key ^ " at N = " ^ string_of_int n ^ ": " ^
                    shown (lookup counts key) ^ ", not " ^ shown expected))
            else []);
        val some =
          none |> maps (fn key =>
            at |> map_filter (fn (n, counts) =>
              (case lookup counts key of
                SOME k =>
                  if k = 0 then NONE
                  else
                    SOME ("family " ^ name ^ ": " ^ string_of_int k ^ " " ^ key ^ " at N = " ^
                      string_of_int n)
              | NONE => NONE)));
        (*a family read by the attempt has no constraints: its counts are per conjunct*)
        val per =
          (case (lookup small denominator, lookup large denominator) of
            (SOME e, SOME e') =>
              if copies name then SOME (e + get small created, e' + get large created)
              else SOME (e, e')
          | (NONE, NONE) => SOME (n, n')
          | _ => NONE);
        (*what a count is bounded per, with its name*)
        fun bound key (e, e') =
          if per_pass name key
          then ((get small points_read, get large points_read), "insertion point read")
          else if copies name then ((e, e'), "constraint and parameter created")
          else ((e, e'), "constraint");
        val growing =
          (case per of
            SOME ee' =>
              small |> map_filter (fn (key, k) =>
                let
                  val k' = get large key;
                  val ((e, e'), what) = bound key ee';
                in
                  if key = denominator orelse exempt name key orelse 10 * k' * e <= 12 * k * e'
                  then NONE
                  else
                    SOME ("family " ^ name ^ ": " ^ key ^ " per " ^ what ^ ": " ^
                      string_of_int k ^ " / " ^ string_of_int e ^ " at N = " ^ string_of_int n ^
                      ", " ^ string_of_int k' ^ " / " ^ string_of_int e' ^ " at N = " ^
                      string_of_int n')
                end)
          | _ => []);
      in few @ other @ some @ growing end
  | compare name results =
      ["family " ^ name ^ ": " ^
        commas (map (fn Exn.Exn exn => Runtime.exn_message exn | Exn.Res _ => "counted")
          [#1 results, #2 results])];

fun test ctxt name =
  Prototype_Readings.recorded_once ctxt name (fn ctxt =>
    let
      (*after a text that exceeds the limit, the later families are not run*)
      fun run [] = []
        | run (((family, term), count) :: rest) =
            let
              val (n, n') = sizes family;
              val results = (count ctxt (term n), count ctxt (term n'));
            in
              (family, results) ::
                (case results of
                  (Exn.Res _, Exn.Res _) => run rest
                | _ => [])
            end;
      val on = Config.get ctxt Coercion_Inference.first_use;
      val results =
        run (map (rpair counts) (families ctxt) @ map (rpair node_counts) (node_families ctxt) @
          map (rpair (node_counts o Config.put T11_Kinds.learn_always true))
            (learning_variants ctxt) @
          (if on then
            map (rpair node_counts) first_use_node_families @
              map (rpair counts) first_use_families
           else []));
      fun show (family, (Exn.Res small, Exn.Res large)) =
            let val (n, n') = sizes family in
              ("family " ^ family) ::
                map (fn ((key, k), (_, k')) =>
                  "  " ^ key ^ ": " ^ string_of_int k ^ " at N = " ^ string_of_int n ^ ", " ^
                    string_of_int k' ^ " at N = " ^ string_of_int n') (small ~~ large)
            end
        | show (family, _) = ["family " ^ family ^ ": no counts"];
    in (maps show results, maps (fn (family, cs) => compare family cs) results) end);

end;
\<close>

ML_val \<open>T14_Families.test \<^context> "counts_t14a.txt"\<close>

end
