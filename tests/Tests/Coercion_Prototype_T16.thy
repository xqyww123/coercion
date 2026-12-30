theory Coercion_Prototype_T16
  imports Coercion_Prototype_T11
begin

text \<open>T16 of the plan (13.5): first use (7.3, the first-use pass; 7.6, C0).  The texts are those
  that the decisions on first use name for T16 (MLML \<^verbatim>\<open>stage3/first_use_review/DECISION.md\<close> 2.6,
  \<^verbatim>\<open>stage3/rule_debate/DECISION.md\<close> section 4) and those of D3 (plan section 3 item 27).
  The pairs of orders that the decisions name are written out; besides, the properties of
  \<open>compare_all\<close> record the reading of the other order of every text in which C0 took a first-use
  type, and assert P4 for the others.

  Three items are read by tests on other theories, whose records hold them:
  \<open>f x \<and> g y \<and> x = y\<close> on \<open>Extended_Real\<close>, with and without \<open>x::real\<close>, is
  \<open>readings_r4_ereal.txt\<close> (\<open>Coercion_Prototype_R4_Ereal\<close>); D3's
  \<open>\<forall>H\<in>S. units (H::'a mon) = {}\<close> on \<open>Main\<close> is \<open>readings_r4_main.txt\<close>
  (\<open>Coercion_Prototype_R4_Main\<close>, session \<open>Coercion_Tests_Main\<close>); \<open>M A = 0 \<Longrightarrow> A \<in> sets M\<close>,
  which reaches step 2 of 7.6 "when nothing else can move", and its other order, on the stand-ins
  of the waiting operators, are \<open>readings_t16_waiting.txt\<close> and
  \<open>readings_t16_waiting_step2.txt\<close> (\<open>Coercion_Loss\<close>).

  Stand-ins:
  \<^item> \<open>xs !! i\<close> (\<open>inth\<close>) is the \<open>nth\<close> of a list at an \<open>int\<close> (HOL-IMP's \<open>Compiler.thy\<close>);
  \<^item> \<open>mon_op\<close> is the decisions' \<open>op :: 'c mon \<Rightarrow> 'c \<Rightarrow> bool\<close> (\<open>op\<close> is a keyword);
  \<^item> \<open>dot_xpos x\<close>, \<open>dot_fi x\<close>, \<open>dot_gi x\<close> are the field accesses \<open>x.xpos\<close>, \<open>x.f\<close>, \<open>x.g\<close>,
    decided by the head of the type of \<open>x\<close> (kind \<open>t16_field\<close>, as the kind \<open>field\<close> of T11):
    \<open>xpos\<close> and \<open>f_point\<close> on \<open>point\<close>, both of value \<open>int\<close>, and \<open>g_int\<close> on \<open>int\<close>.\<close>

consts
  inth :: "'a list \<Rightarrow> int \<Rightarrow> 'a"  (infixl \<open>!!\<close> 100)
  mb :: "real \<Rightarrow> nat \<Rightarrow> real"
  mon_op :: "'c mon \<Rightarrow> 'c \<Rightarrow> bool"
  on_rl :: "real list \<Rightarrow> bool"
  f_point :: "point \<Rightarrow> int"
  g_int :: "int \<Rightarrow> bool"
  dot_xpos :: "'a \<Rightarrow> 'b"
  dot_fi :: "'a \<Rightarrow> 'b"
  dot_gi :: "'a \<Rightarrow> 'b"

text \<open>A carrier of a field access forbids a coercion on its object (11.8).\<close>

declare [[coercion_args dot_xpos -]] [[coercion_args dot_fi -]] [[coercion_args dot_gi -]]

setup \<open>fn thy =>
  let fun const c = Const (c, Sign.the_const_type thy c) in
    Context.theory_map
      (Deferred_Node.add_node_kind "t16_field"
        (T11_Kinds.field_kind "t16_field" T11_Kinds.field_active false
          [(\<^const_name>\<open>dot_xpos\<close>, "xpos"), (\<^const_name>\<open>dot_fi\<close>, "f"),
           (\<^const_name>\<open>dot_gi\<close>, "g")]
          [("xpos", const \<^const_name>\<open>xpos\<close>), ("f", const \<^const_name>\<open>f_point\<close>),
           ("g", const \<^const_name>\<open>g_int\<close>)])) thy
  end\<close>

ML \<open>
structure T16 =
struct

(*a text that the decisions say reads the same in both orders, with the reason they give: P4
  asserted; the first-use types C0 took in each order recorded*)
fun same_in_both_orders ctxt name cases =
  Prototype_Readings.recorded ctxt name (fn ctxt =>
    let
      fun check_case (src, reason) =
        let
          val s = Input.string_of src;
          val t = Syntax.parse_term ctxt (Syntax.implode_input src);
          val (r, k, m) = Prototype_Readings.check_first_use ctxt t;
          val (r', k', m') =
            Prototype_Readings.check_first_use ctxt (Prototype_Readings.mirror t);
          fun line label r k =
            "  " ^ label ^ T11_Setup.result ctxt r ^ "   (first-use types taken: " ^
              string_of_int k ^ ")";
        in
          ([s ^ ": " ^ reason, line "as written:  " r k, line "other order: " r' k'],
           (if Prototype_Readings.same_result ctxt (Exn.map_res Prototype_Readings.mirror r, r')
            then []
            else [s ^ ": the two orders read differently"]) @
           (if m + m' = 0 then []
            else
              [s ^ ": a parameter that gives no type has a head after a pass: " ^
                string_of_int (m + m')]))
        end;
      val results = map check_case cases;
    in (maps #1 results, maps #2 results) end);

fun string_of_typ ctxt = Pretty.unformatted_string_of o Syntax.pretty_typ ctxt;

(*P6 (c): the readings of a text with the variables given declared at the types given*)
fun declared ctxt cases =
  cases |> map (fn (src, decls) =>
    let
      val ctxt' = fold (fn (x, T) => Variable.declare_term (Free (x, T))) decls ctxt;
      val label =
        Input.string_of src ^ ", with " ^
          commas (map (fn (x, T) => x ^ " :: " ^ string_of_typ ctxt T) decls) ^ " declared";
    in
      Prototype_Readings.reading_case ctxt' (Prototype_Readings.show ctxt')
        (label, fn ctxt'' => Syntax.read_term ctxt'' (Syntax.implode_input src))
    end);

(*P6 (b): each free variable of the engine's reading that the context does not declare, declared
  alone at the type the reading gives it: "same", or the reading then*)
fun declared_alone ctxt srcs =
  let
    val new = Config.put Coercion_Inference.coercion_legacy false ctxt;
    fun lines src =
      (case T11_Setup.read new src of
        Exn.Res t =>
          Input.string_of src ::
            (rev (Term.add_frees t [])
              |> filter (fn (x, _) => is_none (Proof_Context.def_type ctxt (x, ~1)))
              |> map (fn (x, T) =>
                let val r = T11_Setup.read (Variable.declare_term (Free (x, T)) new) src in
                  "  " ^ x ^ " :: " ^ string_of_typ ctxt T ^ " declared alone: " ^
                    (if Prototype_Readings.same_result ctxt (Exn.Res t, r) then "same"
                     else T11_Setup.result ctxt r)
                end))
      | r => [Input.string_of src, "  " ^ T11_Setup.result ctxt r]);
  in maps lines srcs end;

end
\<close>


section \<open>Variables without a written type\<close>

text \<open>First-use types that C0 takes (\<open>i :: int\<close>; \<open>x\<close>, \<open>f\<close>, \<open>ns\<close> in both orders), and that
  it does not take (the \<open>P_int\<close> texts, to the rounds).  Then texts of the pass: a type written on a
  binder is known from the start (\<open>\<forall>n::nat\<close>); the shape of \<open>Real_Vector_Spaces.thy:2467\<close>
  (\<open>fr\<close>, \<open>As\<close>, \<open>m0\<close>: \<open>f\<close>, \<open>A\<close>, \<open>m\<close> of the decision); \<open>mb\<close>; a variable whose first-use type is
  not taken passes no type on; a first-use type taken before one that is not, so that C0 runs the
  trial again from the first entry (\<open>z\<close>, then \<open>y\<close>).\<close>

context
  fixes P_int :: "int \<Rightarrow> bool" and fr :: "real \<Rightarrow> 'b" and As :: "nat \<Rightarrow> 'b set" and m0 :: nat
begin

ML_val \<open>
Prototype_Readings.compare_all \<^context> "readings_t16.txt"
 [\<open>0 \<le> i \<Longrightarrow> (xs @ ys) !! i = (if i < size xs then xs !! i else ys !! (i - size xs))\<close>,
  \<open>x \<le> card A \<and> sqrt x = 2\<close>,
  \<open>sqrt x = 2 \<and> x \<le> card A\<close>,
  \<open>sqrt (f i) = 2 \<and> f i \<le> card A\<close>,
  \<open>f i \<le> card A \<and> sqrt (f i) = 2\<close>,
  \<open>sqrt (hd ns) = 2 \<and> hd ns \<le> card A\<close>,
  \<open>hd ns \<le> card A \<and> sqrt (hd ns) = 2\<close>,
  \<open>0 < sqrt (n - 1) \<and> P_int (n - 1)\<close>,
  \<open>P_int (n - 1) \<and> 0 < sqrt (n - 1)\<close>,
  \<open>0 < sqrt (hd ns - 1) \<and> P_int (hd ns)\<close>,
  \<open>P_int (hd ns) \<and> 0 < sqrt (hd ns - 1)\<close>,
  \<open>sqrt y = 2 \<and> y \<le> card A \<and> P_int y\<close>,
  \<open>P_int y \<and> y \<le> card A \<and> sqrt y = 2\<close>,
  \<open>\<forall>n::nat. x \<le> n \<and> sqrt x = 2\<close>,
  \<open>\<exists>X. \<forall>n. fr (X n) \<notin> As m0 \<and> max n (X n) + 1 \<le> X (Suc n)\<close>,
  \<open>k \<le> a \<Longrightarrow> mb a k = c\<close>,
  \<open>x \<le> y \<and> sqrt x = 2 \<and> Suc x = k \<and> P_int y\<close>,
  \<open>x = y \<and> sqrt x = 2 \<and> P_int y\<close>,
  \<open>sqrt z = 2 \<and> sqrt y = 2 \<and> P_int y\<close>]
\<close>

text \<open>P6 in its single forms: (c) only a variable whose first-use type is not taken declared;
  (b) each variable of the texts whose first-use types C0 takes declared alone, at the type the
  reading gives it.\<close>

ML_val \<open>
Prototype_Readings.check_lines \<^context> "readings_t16_declared.txt" (fn ctxt =>
  T16.declared ctxt
   [(\<open>k \<le> a \<Longrightarrow> mb a k = c\<close>, [("k", \<^typ>\<open>nat\<close>)]),
    (\<open>x = y \<and> sqrt x = 2 \<and> P_int y\<close>, [("y", \<^typ>\<open>int\<close>)])] @
  T16.declared_alone ctxt
   [\<open>0 \<le> i \<Longrightarrow> (xs @ ys) !! i = (if i < size xs then xs !! i else ys !! (i - size xs))\<close>,
    \<open>x \<le> card A \<and> sqrt x = 2\<close>,
    \<open>sqrt x = 2 \<and> x \<le> card A\<close>,
    \<open>sqrt (f i) = 2 \<and> f i \<le> card A\<close>,
    \<open>f i \<le> card A \<and> sqrt (f i) = 2\<close>,
    \<open>sqrt (hd ns) = 2 \<and> hd ns \<le> card A\<close>,
    \<open>hd ns \<le> card A \<and> sqrt (hd ns) = 2\<close>,
    \<open>P_int y \<and> y \<le> card A \<and> sqrt y = 2\<close>])
\<close>

end

text \<open>The same reading in both orders, each for the reason the decision gives.\<close>

context
  fixes P_int :: "int \<Rightarrow> bool" and x :: 'a
begin

ML_val \<open>
T16.same_in_both_orders \<^context> "readings_t16_same_order.txt"
 [(\<open>0 < sqrt (n - 1) \<and> P_int n\<close>, "by C0 in one order, by the rounds in the other"),
  (\<open>x \<in> units G \<and> is_grp G\<close>, "by F5")]
\<close>

end


section \<open>Bound variables\<close>

text \<open>A bound variable into whose type a typed term flows takes the type of its binder's context,
  in every binder form, read from positioned source: \<open>\<forall>H\<in>S\<close>, \<open>map\<close>, \<open>let\<close>, the
  \<beta>-redex, and \<open>\<forall>H\<close>, which has no typed context; the six arithmetic texts measured on the
  original, and \<open>case\<close>; a list of lists.  The range is read before the body: variables compared with the bound
  variable see the range's type (\<open>m\<close>), also when the range is typed later in the text (\<open>S1\<close>), and
  for a function-typed slot (\<open>X\<close>).\<close>

context
  fixes S T :: "'a grp set" and K :: "'a grp" and Gs :: "'a grp list" and A :: "nat set"
    and ns :: "nat list" and xss :: "nat list list" and np :: "nat \<times> nat"
    and Fs :: "(nat \<Rightarrow> real) set" and k0 n0 :: nat
begin

ML_val \<open>
Prototype_Readings.compare_all \<^context> "readings_t16_binders.txt"
 [\<open>\<forall>H\<in>S. units H = {} \<longrightarrow> H = K\<close>,
  \<open>map (\<lambda>H. units H = {} \<longrightarrow> H = K) Gs\<close>,
  \<open>let H = K in units H = {} \<longrightarrow> H = K\<close>,
  \<open>(\<lambda>H. units H = {} \<longrightarrow> H = K) K\<close>,
  \<open>\<forall>H. units (id H) = {} \<longrightarrow> H = K\<close>,
  \<open>\<forall>x\<in>A. sqrt (x - 1) \<ge> 0\<close>,
  \<open>\<Sum>x\<in>A. sqrt (x - 1)\<close>,
  \<open>\<Union>x\<in>A. {sqrt (x - 1)}\<close>,
  \<open>map (\<lambda>x. sqrt (x - 1)) ns\<close>,
  \<open>let x = hd ns in sqrt (x - 1)\<close>,
  \<open>(\<lambda>x. sqrt (x - 1)) (hd ns)\<close>,
  \<open>case np of (x, z) \<Rightarrow> 0 \<le> sqrt (x - z)\<close>,
  \<open>\<forall>xs\<in>set xss. sqrt (hd xs) > 0\<close>,
  \<open>(\<forall>n\<in>A. n \<le> m) \<and> sqrt m = 2\<close>,
  \<open>\<forall>x\<in>A. sqrt x > 0 \<and> x \<le> m\<close>,
  \<open>\<forall>x\<in>A. x \<le> m \<and> sqrt m = 2\<close>,
  \<open>sqrt x = 2 \<and> x \<in> A\<close>,
  \<open>(\<forall>x\<in>S1. sqrt (x - 1) \<ge> 0) \<and> S1 = A\<close>,
  \<open>(\<forall>H\<in>S1. units H = {} \<longrightarrow> H = K) \<and> S1 = T\<close>,
  \<open>\<forall>X\<in>Fs. X k0 = n0\<close>]
\<close>

end


section \<open>The pass at an application that does not unify\<close>

text \<open>The forced steps on that one constraint, then unification of what remains: a pair whose
  first component needs a coercion; a type argument passed through a coercion's own type
  (\<open>g2m\<close>); the decisions' R0 (\<open>f (x, n)\<close>).  With them, idioms of a range on \<open>n :: nat\<close>.\<close>

context
  fixes f :: "real \<times> real \<Rightarrow> bool" and n m :: nat and G :: "real grp"
begin

ML_val \<open>
Prototype_Readings.compare_all \<^context> "readings_t16_pass.txt"
 [\<open>f (n, y) \<and> y = m\<close>,
  \<open>mon_op G y \<and> y = m\<close>]
\<close>

end

context
  fixes f :: "real \<times> int \<Rightarrow> bool" and n :: nat
begin

ML_val \<open>
Prototype_Readings.compare_all \<^context> "readings_t16_nat.txt"
 [\<open>f (x, n) \<and> x \<le> card A\<close>,
  \<open>\<forall>k<n. sqrt k \<le> sqrt (n - 1)\<close>,
  \<open>i \<in> {0..<n} \<Longrightarrow> 0 \<le> sqrt i\<close>]
\<close>

end


section \<open>Types written on later occurrences (D3)\<close>

text \<open>A type written on the first occurrence of a variable is its type; one written on a later
  occurrence is a coercion target.  Some of these texts are also read by earlier tests (row 9 and
  \<open>(x1::real) = 2\<close> in \<open>readings_2\<close>, the \<open>p1\<close> texts in \<open>readings_3\<close>, the two \<open>units\<close> texts in
  \<open>readings_r4_cm\<close>).\<close>

context
  fixes S :: "'a grp set" and P_int :: "int \<Rightarrow> bool"
begin

ML_val \<open>
Prototype_Readings.compare_all \<^context> "readings_t16_d3.txt"
 [\<open>n < length xs \<and> (n::real) / 2 < 1\<close>,
  \<open>x \<le> card A \<and> (x::real) = 2\<close>,
  \<open>(y::int)^2 mod (p::nat) = 0 \<Longrightarrow> even (p::int) \<Longrightarrow> y < p\<close>,
  \<open>even (p::int) \<Longrightarrow> (y::int)^2 mod (p::nat) = 0 \<Longrightarrow> y < p\<close>,
  \<open>(n::nat) > 0 \<Longrightarrow> ln (n::real) > 0\<close>,
  \<open>ln (n::real) > 0 \<Longrightarrow> (n::nat) > 0\<close>,
  \<open>(k::int) < length xs \<Longrightarrow> xs ! k = y\<close>,
  \<open>xs ! k = y \<Longrightarrow> (k::int) < length xs\<close>,
  \<open>P x \<and> (x::real) = 2 \<and> P_int x\<close>,
  \<open>(xs :: _ list) \<noteq> [] \<and> hd (xs :: real list) \<le> card A\<close>,
  \<open>\<forall>H\<in>S. units (H::'a mon) = {}\<close>,
  \<open>\<forall>H. units (H::'a mon) = {} \<and> is_grp H\<close>]
\<close>

end


section \<open>Deferred nodes\<close>

text \<open>First use reads decided nodes written out, and a variable compared with a node's value waits
  for the node: \<open>p.xpos\<close> in both orders, against the selector written out; \<open>pp.px\<close>; \<open>q\<close> compared
  with \<open>p.f\<close> before \<open>q.g\<close>, alone and with a node of the kind \<open>var\<close>; a D14 object.  An untyped
  object of a field access is typed before the access is decided (cost F-1: \<open>xs.mem\<close>, against
  \<open>mem\<close> written out).  The last text is meant to have two runs of C0: \<open>H\<close>, the object of
  \<open>H.parent\<close>, at the first, and \<open>y\<close>, compared with its value, after the node is decided.  The
  counts are those of \<open>T11_Setup.counts\<close>.\<close>

context
  fixes p :: point and pp :: pt and r :: real and k0 :: nat and G :: "'a grp"
begin

ML_val \<open>
Prototype_Readings.compare_all \<^context> "readings_t16_nodes.txt"
 [\<open>dot_xpos p \<le> n \<and> sqrt n = 2\<close>,
  \<open>sqrt n = 2 \<and> dot_xpos p \<le> n\<close>,
  \<open>xpos p \<le> n \<and> sqrt n = 2\<close>,
  \<open>sqrt n = 2 \<and> xpos p \<le> n\<close>,
  \<open>dot_px pp = y \<and> sqrt y = 2\<close>,
  \<open>q = dot_fi p \<and> sqrt q = 2 \<and> dot_gi q\<close>,
  \<open>q = dot_fi p \<and> sqrt q = 2 \<and> dot_gi q \<and> vmul k0 r = s\<close>,
  \<open>(\<lambda>t. ldot_xpos t) (mk k) \<le> n \<and> sqrt n = 2\<close>,
  \<open>dot_mem xs k0 \<and> on_rl xs\<close>,
  \<open>mem xs k0 \<and> on_rl xs\<close>,
  \<open>H = G \<and> dot_parent H = y \<and> sqrt k0 = 0\<close>]
\<close>

ML_val \<open>
T11_Setup.counts \<^context> "readings_t16_node_counts.txt"
 [\<open>dot_xpos p \<le> n \<and> sqrt n = 2\<close>,
  \<open>sqrt n = 2 \<and> dot_xpos p \<le> n\<close>,
  \<open>dot_px pp = y \<and> sqrt y = 2\<close>,
  \<open>q = dot_fi p \<and> sqrt q = 2 \<and> dot_gi q\<close>,
  \<open>q = dot_fi p \<and> sqrt q = 2 \<and> dot_gi q \<and> vmul k0 r = s\<close>,
  \<open>(\<lambda>t. ldot_xpos t) (mk k) \<le> n \<and> sqrt n = 2\<close>,
  \<open>dot_mem xs k0 \<and> on_rl xs\<close>,
  \<open>H = G \<and> dot_parent H = y \<and> sqrt k0 = 0\<close>]
\<close>

end


section \<open>Errors\<close>

text \<open>A first use that gives no head imposes nothing (C0 imposes heads only): in \<open>z < 1 \<and> f z\<close>
  the rounds find two greatest types below \<open>complex\<close> that admit \<open>ord\<close>: E4.  The classes' example,
  \<open>tc\<close> and \<open>te\<close> each with a coercion into a head of its own, which stock rejects, reads in both
  orders.\<close>

typedecl tc
typedecl te
typedecl tr
typedecl u1
typedecl u2

consts
  tr2c :: "tr \<Rightarrow> tc"
  tr2e :: "tr \<Rightarrow> te"
  fc :: "tc \<Rightarrow> bool"
  fe :: "te \<Rightarrow> bool"
  tc2u :: "tc \<Rightarrow> u1"
  te2u :: "te \<Rightarrow> u2"

declare [[coercion tr2c]] [[coercion tr2e]] [[coercion tc2u]] [[coercion te2u]]

context
  fixes f :: "complex \<Rightarrow> bool" and w :: tr
begin

ML_val \<open>
Prototype_Readings.compare_all \<^context> "readings_t16_errors.txt"
 [\<open>z < 1 \<and> f z\<close>,
  \<open>fc x \<and> fe y \<and> x = y\<close>]
\<close>

text \<open>The counts of \<open>fc x \<and> fe y \<and> x = y\<close> with \<open>y = w\<close> beside it, in both orders: C0's test
  (Rule 3) refuses the head \<open>te\<close> for \<open>y\<close> at its position in \<open>x = y\<close>, and C0 makes no fit
  trial; the one counted is the round's.\<close>

ML_val \<open>
T11_Setup.counts \<^context> "readings_t16_error_counts.txt"
 [\<open>fc x \<and> fe y \<and> x = y \<and> y = w\<close>,
  \<open>fc x \<and> fe y \<and> y = w \<and> x = y\<close>]
\<close>

end


section \<open>A coercion into \<open>fun\<close>\<close>

text \<open>Last, because it changes every later reading: with a coercion into \<open>fun\<close> the parameter of
  an untyped function variable is still unassigned at C0, and the first-use type \<open>nat \<Rightarrow> real\<close>
  gives heads at two levels.\<close>

typedecl 'a sq

consts sq_nth :: "'a sq \<Rightarrow> nat \<Rightarrow> 'a"

declare [[coercion sq_nth]]

ML_val \<open>
Prototype_Readings.compare_all \<^context> "readings_t16_fun.txt"
 [\<open>sqrt (f i) = 2 \<and> f i \<le> card A\<close>,
  \<open>f i \<le> card A \<and> sqrt (f i) = 2\<close>]
\<close>

text \<open>The audit of R1 (plan 11.8) where a coercion leads into \<open>fun\<close>: an applied variable \<open>f\<close>
  whose first-use type C0 does not take before the last decision, a node \<open>k1z\<close> decided in a
  final round only, and an operand of \<open>f\<close> where coercions are forbidden (\<open>k1kid\<close>, the first
  operand of \<open>k1w2\<close>).  Before the relative reading took C0's data from the state at the last
  decision (plan section 2 item 23), check 1 failed on the first two texts: the relative solve
  skipped the points of \<open>x\<close> and read \<open>x :: nat\<close>, the engine \<open>x :: real\<close> (MLML
  \<open>stage3/legacy_followups/k1_probe\<close>).  In the third, C0 takes the first-use type of \<open>f\<close>.
  Mirrored, the first use of \<open>x\<close> that C0 takes before the last decision is \<open>on_real x\<close>,
  whereas in plain E(C) it is \<open>x \<le> k1n\<close>.\<close>

typedecl 'a k1m

consts
  k1em :: "'a k1m \<Rightarrow> 'a set \<Rightarrow> real"
  k1kid :: "'a \<Rightarrow> 'a"
  k1w2 :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  k1n :: nat
  k1z :: 'a

declare [[coercion k1em]] [[coercion_args k1kid -]] [[coercion_args k1w2 - +]]

setup \<open>
  let
    val kind =
      T11_Kinds.fixed_kind [(\<^const_name>\<open>k1z\<close>, Const (\<^const_name>\<open>k1n\<close>, dummyT))];
  in
    (*decided in final rounds only*)
    Context.theory_map (Deferred_Node.add_node_kind "t16_final"
      {active = #active kind, recognize = #recognize kind,
       examine = fn _ => fn _ => fn _ => Deferred_Node.Wait,
       examine_final = #examine_final kind, report = #report kind, decided = #decided kind})
  end
\<close>

ML_val \<open>
Prototype_Audit.audit \<^context>
 {batch = T11_Setup.batch_term, hand = [],
  cases =
    map (rpair ("6.4: C0 takes the first use of x, at on_real x, before the last decision " ^
        "(k1z in a final round); in plain E(C) the first use of x is x \<le> k1n, which gives nat"))
      ["on_real (k1kid (f x)) \<and> k1w2 (f x) k1n \<and> on_real x \<and> x \<le> k1z (mirrored)",
       "on_real (k1kid (f x)) \<and> k1w2 (f x) k1n \<and> sqrt x = 2 \<and> x \<le> k1z (mirrored)",
       "on_real (k1kid (f x)) \<and> on_real x \<and> x \<le> k1z (mirrored)"],
  expected = []}
 "readings_t16_audit.txt"
 [\<open>on_real (k1kid (f x)) \<and> k1w2 (f x) k1n \<and> on_real x \<and> x \<le> k1z\<close>,
  \<open>on_real (k1kid (f x)) \<and> k1w2 (f x) k1n \<and> sqrt x = 2 \<and> x \<le> k1z\<close>,
  \<open>on_real (k1kid (f x)) \<and> on_real x \<and> x \<le> k1z\<close>]
\<close>

end
