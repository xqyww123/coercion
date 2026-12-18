theory Coercion_Redesign
  imports Coercion_Prototype_Test "HOL-Library.Landau_Symbols"
begin

text \<open>Texts that decide the rules by which first use types an untyped variable (the pass, C0 by
  its test, no check after its steps), from the probes of the redesign: each list is read with
  the switch \<open>Coercion_Inference.first_use\<close> on, under every setting of the solver, and compared
  with its record \<open>readings_redesign_1_k.first_use.txt\<close>.  Where the order of operands is the
  point, both orders are texts of their own.\<close>

text \<open>Stand-ins (no coercion into fun here).\<close>

typedecl 'a mon
typedecl 'a grp
typedecl tr typedecl tc typedecl te typedecl u1 typedecl u2
typedecl 'a cell
typedecl 'a row
typedecl 'a box
typedecl c3tx
typedecl c3ty

consts
  nth_prime :: "nat \<Rightarrow> nat"
  harm :: "nat \<Rightarrow> 'a::real_normed_field"
  g2m :: "'a grp \<Rightarrow> 'a mon"
  units :: "'a mon \<Rightarrow> 'a set"
  is_grp :: "'a grp \<Rightarrow> bool"
  P_int :: "int \<Rightarrow> bool"
  on_real :: "real \<Rightarrow> bool"
  on_rl :: "real list \<Rightarrow> bool"
  on_rs :: "real set \<Rightarrow> bool"
  inth :: "'a list \<Rightarrow> int \<Rightarrow> 'a"  (infixl \<open>!!\<close> 100)
  mb :: "real \<Rightarrow> nat \<Rightarrow> real"
  tr2c :: "tr \<Rightarrow> tc"
  tr2e :: "tr \<Rightarrow> te"
  tc2u :: "tc \<Rightarrow> u1"
  te2u :: "te \<Rightarrow> u2"
  fc :: "tc \<Rightarrow> bool"
  fe :: "te \<Rightarrow> bool"
  csmult :: "'a::times \<Rightarrow> 'a cell \<Rightarrow> 'a cell"
  unit_cell :: "'a::one cell"
  pick2 :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"
  row_of :: "'a cell \<Rightarrow> 'a row"
  Cc :: "complex cell"
  sbox :: "'a set \<Rightarrow> 'a box"
  box2list :: "'a box \<Rightarrow> 'a list"
  c3r2tx :: "real \<Rightarrow> c3tx"
  c3tx2ty :: "c3tx \<Rightarrow> c3ty"

declare [[coercion g2m]] [[coercion tr2c]] [[coercion tr2e]] [[coercion tc2u]] [[coercion te2u]]
  [[coercion row_of]] [[coercion box2list]] [[coercion c3r2tx]] [[coercion c3tx2ty]]

class c3dst = fixes c3dst :: "'a \<Rightarrow> 'a \<Rightarrow> real"

instantiation real :: c3dst
begin
definition "c3dst (x::real) y = \<bar>x - y\<bar>"
instance ..
end

instantiation prod :: (c3dst, c3dst) c3dst
begin
definition "c3dst p q = c3dst (fst p) (fst q) + c3dst (snd p) (snd q)"
instance ..
end

consts
  c3pp :: "(int \<times> int) \<times> (int \<times> int)"
  c3cpp :: "(int \<times> int) \<times> (int \<times> int) \<Rightarrow> bool"
  c3pr :: "'a::normalization_semidom \<Rightarrow> bool"
  c3on_pt :: "int \<times> int \<Rightarrow> bool"

context
  fixes A :: "'a set" and An :: "nat set" and ns :: "nat list" and n0 :: nat and i0 :: int
    and r :: real and q :: rat and x0 :: real and nx :: real and zr :: real
    and cf :: "nat \<Rightarrow> int" and fr :: "real \<Rightarrow> 'c" and As :: "nat \<Rightarrow> 'c set" and m0 :: nat
    and hh :: "nat \<Rightarrow> real" and tt :: "nat \<Rightarrow> nat" and x1 :: nat
    and K :: "'b grp" and T :: "'b grp set" and bi :: "int box" and e0 :: c3tx
    and ps :: "(int \<times> int) list" and l0 :: int
begin

text \<open>A. The three AFP texts.\<close>

ML_val \<open>
Prototype_Readings.compare_all (Prototype_Readings.first_use_only \<^context>)
  "readings_redesign_1_1.txt"
 [\<open>nth_prime \<in> O(\<lambda>n. (n + 1) * ln (n + 1) + (n + 1) * ln (12 / exp 1))\<close>,
  \<open>(\<lambda>n::nat. -ln (1 - 1 / n) - 1 / n) \<in> O(\<lambda>n. 1 / n ^ 2)\<close>,
  \<open>(\<lambda>n. harm n - (ln n + euler_mascheroni + 1 / (2 * n))) \<in> O(\<lambda>n. 1 / n ^ 2)\<close>]
\<close>

text \<open>B. An untyped variable compared or combined with a term of mixed types; then texts whose
  first use is a comparison with a smaller type than a later use.\<close>

ML_val \<open>
Prototype_Readings.compare_all (Prototype_Readings.first_use_only \<^context>)
  "readings_redesign_1_2.txt"
 [\<open>c = 2 * pi * \<i>\<close>,
  \<open>cos (x + n0 * (2 * pi)) = cos x\<close>,
  \<open>nx' = n0 * x0 ^ (n0 - 1) - nx\<close>,
  \<open>exp w = exp z \<longleftrightarrow> (\<exists>n::int. w = z + (of_int (2 * n) * pi) * \<i>)\<close>,
  \<open>\<exists>k::int. a1 - a2 = 2 * k * pi\<close>,
  \<open>z' = cf n0 + 1 / zr\<close>,
  \<open>y = n0 * x0 + nx\<close>,
  \<open>x = n0 + r\<close>,
  \<open>x \<le> card A \<and> z = x + r\<close>,
  \<open>xs = [x, n0, r]\<close>,
  \<open>S = {x, n0, r}\<close>,
  \<open>x = ln n0\<close>,
  \<open>y = n0 / 2\<close>,
  \<open>rr \<le> k \<Longrightarrow> nat \<lceil>rr - real k\<rceil> \<le> k - nat \<lfloor>rr\<rfloor>\<close>,
  \<open>(\<forall>x\<ge>x1. b * x + hh x = real (tt x)) \<and> on_real b\<close>,
  \<open>(\<forall>p\<in>set ps. l0 - d \<le> fst p \<and> fst p \<le> l0 + d) \<and> on_real d\<close>]
\<close>

text \<open>C. Plan 7.6 C0, section 2 items 2, 3, 7, example 9.\<close>

ML_val \<open>
Prototype_Readings.compare_all (Prototype_Readings.first_use_only \<^context>)
  "readings_redesign_1_3.txt"
 [\<open>(\<forall>x\<in>S. ln (x - 1) = 0) \<and> S = An\<close>,
  \<open>fc x \<and> fe y \<and> x = y\<close>,
  \<open>y = csmult r Cc\<close>,
  \<open>x powr i = 1 \<and> nat i = 2\<close>,
  \<open>0 < sqrt (n - 1) \<and> P_int (n - 1)\<close>,
  \<open>sqrt y = 2 \<and> y \<le> card A \<and> P_int y\<close>,
  \<open>0 < sqrt (n - 1) \<and> P_int n\<close>,
  \<open>P_int n \<and> 0 < sqrt (n - 1)\<close>,
  \<open>x \<in> units G \<and> is_grp G\<close>,
  \<open>is_grp G \<and> x \<in> units G\<close>,
  \<open>sqrt x = 2 \<and> x \<le> card A\<close>,
  \<open>x \<le> card A \<and> sqrt x = 2\<close>,
  \<open>0 < sqrt (n div 2) \<and> P_int n\<close>,
  \<open>\<forall>n::nat. sqrt n \<le> n - 1\<close>,
  \<open>x = q \<and> x = r\<close>]
\<close>

text \<open>D. The table of plan section 3 item 25 point 2.\<close>

ML_val \<open>
Prototype_Readings.compare_all (Prototype_Readings.first_use_only \<^context>)
  "readings_redesign_1_4.txt"
 [\<open>\<forall>x\<in>An. sqrt (x - 1) \<ge> 0\<close>,
  \<open>on_real (let x = hd ns in sqrt (x - 1))\<close>,
  \<open>on_rl (map (\<lambda>x. sqrt (x - 1)) ns)\<close>,
  \<open>on_real ((\<lambda>x. sqrt (x - 1)) (hd ns))\<close>,
  \<open>on_real (\<Sum>x\<in>An. sqrt (x - 1))\<close>,
  \<open>on_rs (\<Union>x\<in>An. {sqrt (x - 1)})\<close>]
\<close>

text \<open>E. Texts of the earlier rulings.\<close>

ML_val \<open>
Prototype_Readings.compare_all (Prototype_Readings.first_use_only \<^context>)
  "readings_redesign_1_5.txt"
 [\<open>f x \<le> n0 \<and> f y = r\<close>,
  \<open>\<forall>x\<in>An. x \<le> r\<close>,
  \<open>x \<le> card A \<and> {x, r} = S\<close>,
  \<open>rr \<le> k \<and> k = n0 \<and> on_real (rr - real k)\<close>,
  \<open>on_real x \<and> P_int x \<and> y = x\<close>,
  \<open>0 \<le> i \<Longrightarrow> (xs @ ys) !! i = (if i < size xs then xs !! i else ys !! (i - size xs))\<close>,
  \<open>sgn x = sgn (Re x) \<longleftrightarrow> x \<in> \<real>\<close>,
  \<open>\<exists>X. \<forall>n. fr (X n) \<notin> As m0 \<and> max n (X n) + 1 \<le> X (Suc n)\<close>,
  \<open>k \<le> a \<Longrightarrow> mb a k = c\<close>,
  \<open>\<forall>x\<in>An. sqrt x > 0 \<and> x \<le> m\<close>,
  \<open>(\<forall>x\<in>S. sqrt (x - 1) \<ge> 0) \<and> S = An\<close>,
  \<open>(\<forall>H\<in>S. units H = {} \<longrightarrow> H = K) \<and> S = T\<close>,
  \<open>x = y \<and> sqrt x = 2 \<and> P_int y\<close>,
  \<open>x \<le> y \<and> sqrt x = 2 \<and> Suc x = k \<and> P_int y\<close>,
  \<open>\<forall>H. units (id H) = {} \<longrightarrow> H = K\<close>]
\<close>

text \<open>F. The loss classes of census run 3 (texts of Census3_Probe), and D3.\<close>

ML_val \<open>
Prototype_Readings.compare_all (Prototype_Readings.first_use_only \<^context>)
  "readings_redesign_1_6.txt"
 [\<open>c3dst c d < 1 \<and> c3on_pt c \<and> c3on_pt d\<close>,
  \<open>let (c0, c1) = c3pp in c3dst c0 c1 < 1 \<and> c3cpp (c0, c1)\<close>,
  \<open>n \<noteq> 0 \<Longrightarrow> \<bar>(\<Sum>p | c3pr p \<and> p \<le> n. ln p / of_nat p) - ln n\<bar> \<le> 7\<close>,
  \<open>{e0} = \<Union>{{x} |x. x \<in> \<rat>}\<close>,
  \<open>y = csmult (r * \<i>) unit_cell\<close>,
  \<open>Cc = pick2 (csmult q unit_cell) unit_cell\<close>,
  \<open>bi = sbox {n0}\<close>,
  \<open>sbox {r} = sbox {n0}\<close>,
  \<open>(n::nat) > 0 \<Longrightarrow> ln (n::real) > 0\<close>,
  \<open>ln (n::real) > 0 \<Longrightarrow> (n::nat) > 0\<close>,
  \<open>n < length xs \<and> (n::real) / 2 < 1\<close>,
  \<open>(k::int) < length xs \<Longrightarrow> xs ! k = y\<close>]
\<close>

end

end
