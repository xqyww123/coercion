theory Coercion_Redesign2
  imports Coercion_Redesign
begin

text \<open>Texts that decide the rules by which first use types an untyped variable (the pass, C0 by
  its test, no check after its steps), from the probes of the redesign: each list is read with
  the switch \<open>Coercion_Inference.first_use\<close> on, under every setting of the solver, and compared
  with its record \<open>readings_redesign_2_k.first_use.txt\<close>.  Where the order of operands is the
  point, both orders are texts of their own.\<close>

text \<open>The texts the review and the decision on the first-use term ask for.\<close>

typedecl l2 typedecl m1 typedecl m2 typedecl kk typedecl tu typedecl l0

consts
  l2m1 :: "l2 \<Rightarrow> m1" l2m2 :: "l2 \<Rightarrow> m2" kkm2 :: "kk \<Rightarrow> m2"
  l0tu :: "l0 \<Rightarrow> tu" l0m2 :: "l0 \<Rightarrow> m2" tum1 :: "tu \<Rightarrow> m1"
  on_tu :: "tu \<Rightarrow> bool"
  c3cg :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"

declare [[coercion l2m1]] [[coercion l2m2]] [[coercion kkm2]] [[coercion l0tu]] [[coercion l0m2]]
  [[coercion tum1]]

context
  fixes A :: "'a set" and n0 :: nat and m0 :: nat and i0 :: int and r :: real and q :: rat
    and hh :: "nat \<Rightarrow> real" and tt :: "nat \<Rightarrow> nat" and x1 :: nat
    and q2 :: l2 and r2 :: kk and bb :: bool and oo :: "nat option"
begin

text \<open>G. Operand order and the end of the first use (rulings 1, 2; the decision's section 6).\<close>

ML_val \<open>
Prototype_Readings.compare_all (Prototype_Readings.first_use_only \<^context>)
  "readings_redesign_2_1.txt"
 [\<open>y = r + x * n0\<close>,
  \<open>y = x * n0 + r\<close>,
  \<open>r = x * n0\<close>,
  \<open>x * n0 = r\<close>,
  \<open>x = x * n0 + r\<close>,
  \<open>x * n0 + r = x\<close>,
  \<open>y = n0 + x * r + \<i>\<close>,
  \<open>y = x * r + n0 + \<i>\<close>,
  \<open>z = m0 + y * n0 + r\<close>,
  \<open>z = y * n0 + m0 + r\<close>,
  \<open>xs = [r, n0, x]\<close>,
  \<open>S = {r, n0, x}\<close>,
  \<open>S = {\<i>, r, n0, x}\<close>,
  \<open>S = {x, n0, r, \<i>}\<close>,
  \<open>(\<forall>x\<ge>x1. hh x + b * x = real (tt x)) \<and> on_real b\<close>,
  \<open>(\<forall>x. b * x + hh x = real (tt x)) \<and> on_real b\<close>,
  \<open>(\<forall>x. real (tt 0) + b * x = hh x) \<and> on_real b\<close>,
  \<open>(\<forall>x. b * x + real (tt 0) = hh x) \<and> on_real b\<close>,
  \<open>rr \<le> k \<Longrightarrow> nat \<lceil>real k - rr\<rceil> \<le> k\<close>,
  \<open>c3cg n0 x i0\<close>,
  \<open>c3cg x n0 i0\<close>,
  \<open>c3cg i0 n0 x\<close>,
  \<open>(if bb then r else x + n0) = z\<close>,
  \<open>(case oo of None \<Rightarrow> r | Some a \<Rightarrow> x + n0) = z\<close>]
\<close>

text \<open>H. Sorts (rulings 6, 15; the decision's section 6).\<close>

ML_val \<open>
Prototype_Readings.compare_all (Prototype_Readings.first_use_only \<^context>)
  "readings_redesign_2_2.txt"
 [\<open>ln x = 0 \<and> x \<le> card A\<close>,
  \<open>x \<le> card A \<and> ln x = 0\<close>,
  \<open>(x \<le> n0) = (y \<le> r)\<close>,
  \<open>card {x, n0} \<le> card {r}\<close>,
  \<open>on_real (sqrt (x + 1))\<close>,
  \<open>on_real (sqrt (x + n0))\<close>,
  \<open>ln (x + n0) + r \<le> 0\<close>,
  \<open>y mod 2 = 0 \<and> z = y + n0 + r\<close>,
  \<open>z = n0 mod 2 + r\<close>,
  \<open>z = r + n0 mod 2\<close>,
  \<open>z = (x + n0) mod 2 + r\<close>,
  \<open>even y \<and> z = y + r\<close>,
  \<open>even y \<and> z = r + y\<close>,
  \<open>even y \<and> z = y * pi\<close>,
  \<open>even y \<and> z = pi * y\<close>,
  \<open>even y \<and> z = y * pi + n0\<close>,
  \<open>n' = n0 - 1 / 24\<close>,
  \<open>ln y > 0 \<and> x = n0 - y\<close>]
\<close>

text \<open>I. C0's test (rulings 3, 7, 13, 14, 16).\<close>

ML_val \<open>
Prototype_Readings.compare_all (Prototype_Readings.first_use_only \<^context>)
  "readings_redesign_2_3.txt"
 [\<open>fc x \<and> fe y \<and> x = y\<close>,
  \<open>fc x \<and> fe y \<and> id x = y\<close>,
  \<open>on_tu x \<and> (if bb then x else q2) = r2\<close>,
  \<open>(if bb then x else q2) = r2 \<and> on_tu x\<close>,
  \<open>on_tu x \<and> (if bb then x else q2) = r2 \<and> sqrt z = 2 \<and> z \<le> card A\<close>,
  \<open>on_tu x \<and> (if bb then x else q2) = r2 \<and> x2 = q \<and> x2 = r\<close>,
  \<open>x = r \<and> (x + 1) mod 2 = 0\<close>,
  \<open>x = r \<and> (x + 1) mod 2 = 0 \<and> sqrt y = 2 \<and> y \<le> card A\<close>,
  \<open>x = r \<and> (x + 1) mod 2 = 0 \<and> sqrt z = 2 \<and> z \<le> card A\<close>,
  \<open>x = y \<and> x mod 2 = 0 \<and> sqrt y = 2\<close>]
\<close>

end

end
