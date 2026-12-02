theory Coercion_Prototype_T14_Counts
  imports Coercion_Prototype_Order
begin

text \<open>T14 (a) of the plan: the operation counts of the incremental solver per subtype constraint
  do not grow with the size of the text.  For the families of 13.4 that need no deferred node
  (family 8 needs nodes), the count per subtype constraint generated at N = 1000 is at most 1.2
  times the one at N = 100, for every count but the two of family 11 that the plan's P11 excepts.
  Some families must reach a count, so that they do the work they are there for: family 12 at
  least N - 2 constraints that enter against the order, family 14 at least N constraints that a
  merge enters into the order, family 15 at least N steps of sweeps of waiting parts.  The counts
  are written to \<open>counts_t14a.txt\<close>.  The terms are built in ML.  A text that takes longer
  than a minute fails, and the families after it are not run.\<close>

text \<open>Family 14: \<open>ibox\<close> has no map function and no coercion, so that a parameter below
  \<open>?a ibox\<close> gets this head by a forced step, and the arguments are merged.\<close>

typedecl 'a ibox

consts
  on_real :: "real \<Rightarrow> bool"
  rel :: "'a ibox \<Rightarrow> 'a \<Rightarrow> bool"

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
        in Context.theory_map (Coercion_Prototype.add_coercion c) thy' end;
      val (_, thy'') =
        Sign.declare_const_global
          ((Binding.name ("on_" ^ forest), T 0 [a, b] --> HOLogic.boolT), NoSyn) thy';
    in fold view (1 upto k - 1) thy'' end;
in declare "fa" 10 #> declare "fb" 100 end
\<close>

ML \<open>
structure T14_Families =
struct

fun const c = Const (c, dummyT);
fun conjs ts = foldr1 (fn (t, u) => const \<^const_name>\<open>HOL.conj\<close> $ t $ u) ts;
fun var x k T = Free (x ^ string_of_int k, T);
fun nat_int k = if k mod 2 = 0 then \<^typ>\<open>int\<close> else \<^typ>\<open>nat\<close>;
fun mixed k = nth [\<^typ>\<open>nat\<close>, \<^typ>\<open>int\<close>, \<^typ>\<open>real\<close>] (k mod 3);
val on_real = const \<^const_name>\<open>on_real\<close>;
fun eq t u = const \<^const_name>\<open>HOL.eq\<close> $ t $ u;
fun le t u = const \<^const_name>\<open>less_eq\<close> $ t $ u;
fun plus t u = const \<^const_name>\<open>plus\<close> $ t $ u;
val real = \<^typ>\<open>real\<close> and nat = \<^typ>\<open>nat\<close>;
fun upto1 n = 1 upto n;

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

(*family 3's term; also the end of family 15*)
fun sum n =
  on_real $
    plus (fold (fn k => fn t => plus t (var "a" k (nat_int k))) (2 upto n) (var "a" 1 nat))
      (Free ("r", real));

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
    fn n => conjs (map (fn k => on_real $ (var "f" k dummyT $ var "n" k nat)) (upto1 n) @ [sum n]))];

(*the counts of the incremental solver on a text; a text that takes longer than the limit fails*)
val limit = Time.fromSeconds 60;
fun counts ctxt t =
  Exn.result (Timeout.apply limit (Coercion_Prototype.infer_operation_counts
    (ctxt |> Config.put Coercion_Prototype.solver "fast"
      |> Config.put Coercion_Prototype.check_mode "none"))) [t];

val denominator = "subtype constraints generated";

(*the exception that P11 of the plan states: in a round whose combined assignment clashes, every
  single trial assigns the parameter of the variable without a written type again, and looks at
  each of its constraints*)
fun exempt family key =
  String.isPrefix "11 " family andalso
    member (op =)
      ["updates of the occurrence index", "constraints and obligations the worklist rule looks at"]
      key;

(*a count that a family must reach, so that it does the work it is there for*)
val minimums =
 [("12", "constraints that enter against the order", fn n => n - 2),
  ("14", "constraints a merge enters into the order", I),
  ("15", "steps of sweeps of waiting parts", I)];

(*the failures of one family*)
fun compare name (Exn.Res small, Exn.Res large) =
      let
        fun get counts key = the (AList.lookup (op =) counts key);
        val (e, e') = (get small denominator, get large denominator);
        val few =
          minimums |> maps (fn (prefix, key, least) =>
            if String.isPrefix prefix name then
              [(100, small), (1000, large)] |> map_filter (fn (n, counts) =>
                if get counts key >= least n then NONE
                else
                  SOME ("family " ^ name ^ ": " ^ string_of_int (get counts key) ^ " " ^ key ^
                    " at N = " ^ string_of_int n))
            else []);
      in
        few @ (small |> map_filter (fn (key, k) =>
          let val k' = get large key in
            if key = denominator orelse exempt name key orelse 10 * k' * e <= 12 * k * e'
            then NONE
            else
              SOME ("family " ^ name ^ ": " ^ key ^ " per constraint: " ^ string_of_int k ^
                " / " ^ string_of_int e ^ " at N = 100, " ^ string_of_int k' ^ " / " ^
                string_of_int e' ^ " at N = 1000")
          end))
      end
  | compare name results =
      ["family " ^ name ^ ": " ^
        commas (map (fn Exn.Exn exn => Runtime.exn_message exn | Exn.Res _ => "counted")
          [#1 results, #2 results])];

fun test ctxt name =
  let
    (*after a text that exceeds the limit, the later families are not run*)
    fun run [] = []
      | run ((family, term) :: rest) =
          let val results = (counts ctxt (term 100), counts ctxt (term 1000)) in
            (family, results) ::
              (case results of
                (Exn.Res _, Exn.Res _) => run rest
              | _ => [])
          end;
    val results = run (families ctxt);
    fun show (family, (Exn.Res small, Exn.Res large)) =
          ("family " ^ family) ::
            map (fn ((key, k), (_, k')) =>
              "  " ^ key ^ ": " ^ string_of_int k ^ " at N = 100, " ^ string_of_int k' ^
                " at N = 1000") (small ~~ large)
      | show (family, _) = ["family " ^ family ^ ": no counts"];
    val _ = File.write (Prototype_Readings.file ctxt name) (cat_lines (maps show results) ^ "\n");
  in Prototype_Readings.conclude ctxt name (maps (fn (family, cs) => compare family cs) results) end;

end;
\<close>

ML_val \<open>T14_Families.test \<^context> "counts_t14a.txt"\<close>

end
