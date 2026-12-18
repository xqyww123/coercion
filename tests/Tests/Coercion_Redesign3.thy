theory Coercion_Redesign3
  imports Coercion_Redesign2
begin

text \<open>Texts that decide the rules by which first use types an untyped variable (the pass, C0 by
  its test, no check after its steps), from the probes of the redesign: each list is read with
  the switch \<open>Coercion_Inference.first_use\<close> on, under every setting of the solver, and compared
  with its record \<open>readings_redesign_3_k.first_use.txt\<close>.  Where the order of operands is the
  point, both orders are texts of their own.\<close>

text \<open>The texts of the re-review (MLML \<^verbatim>\<open>stage3/redesign/review2/RULINGS.md\<close>).\<close>

consts
  c3h :: "real \<Rightarrow> int"
  c3fn :: "nat \<Rightarrow> bool"

text \<open>Stand-ins of review 5 (block L): \<open>cl\<close> has no map function, so its argument is
  invariant.\<close>

typedecl 'a cl

consts
  mkc :: "'a \<Rightarrow> 'a cl"
  rc :: "real cl \<Rightarrow> bool"
  on_ps :: "(real \<times> int) set \<Rightarrow> bool"
  on_pp :: "real \<times> real \<Rightarrow> bool"
  on_i :: "int \<Rightarrow> bool"

context
  fixes A :: "'a set" and An :: "nat set" and Rs :: "real set" and n0 :: nat and m0 :: nat
    and i0 :: int and r :: real and ns :: "nat list" and rs :: "real list"
    and cf :: "nat \<Rightarrow> int" and hh :: "nat \<Rightarrow> real" and bb :: bool and oo :: "nat option"
begin

text \<open>J. Ruling 1: which occurrence decides; the corners for three places.  Ruling 5.  Ruling 3.
  Ruling 11.\<close>

ML_val \<open>
Prototype_Readings.compare_all (Prototype_Readings.first_use_only \<^context>)
  "readings_redesign_3_1.txt"
 [\<open>z = x * nat \<lfloor>sqrt x\<rfloor>\<close>,
  \<open>z = nat \<lfloor>sqrt x\<rfloor> * x\<close>,
  \<open>c3cg n0 x (c3h x)\<close>,
  \<open>c3cg x (c3h x) n0\<close>,
  \<open>c3cg (c3h x) n0 x\<close>,
  \<open>c3cg n0 x (w + x + r)\<close>,
  \<open>c3cg n0 (w + x + r) x\<close>,
  \<open>insert x An = S\<close>,
  \<open>x ^ k = r\<close>,
  \<open>x + y \<le> n0\<close>,
  \<open>case_nat r (\<lambda>k. x + n0) m0 = z\<close>,
  \<open>case_option r (\<lambda>a. x + n0) oo = z\<close>]
\<close>

text \<open>K. Ruling 2: operands whose types have arguments; ruling 16.\<close>

ML_val \<open>
Prototype_Readings.compare_all (Prototype_Readings.first_use_only \<^context>)
  "readings_redesign_3_2.txt"
 [\<open>ys = (if bb then ns else rs)\<close>,
  \<open>ys = (if bb then rs else ns)\<close>,
  \<open>(case oo of None \<Rightarrow> ns | Some a \<Rightarrow> rs) = ys\<close>,
  \<open>(case oo of None \<Rightarrow> rs | Some a \<Rightarrow> ns) = ys\<close>,
  \<open>xss = [ns, rs]\<close>,
  \<open>xss = [rs, ns]\<close>,
  \<open>p = (if bb then (n0, n0) else (r, r))\<close>,
  \<open>p = (if bb then (r, r) else (n0, n0))\<close>,
  \<open>g = (if bb then cf else hh)\<close>,
  \<open>g = (if bb then hh else cf)\<close>,
  \<open>g = (if bb then c3fn else on_real)\<close>,
  \<open>g = (if bb then on_real else c3fn)\<close>,
  \<open>[x, n0] = rs\<close>,
  \<open>rs = [x, n0]\<close>,
  \<open>Ss = (if bb then An else Rs)\<close>,
  \<open>Ss = (if bb then Rs else An)\<close>,
  \<open>[n0, x] = [r, r]\<close>,
  \<open>[r, r] = [n0, x]\<close>]
\<close>

text \<open>L. Rulings 6, 12, 13, 14: sharing; no type.  The last six: review 5 (a fixed position
  where unification fails, related part by part; a mark at a fixed position).\<close>

ML_val \<open>
Prototype_Readings.compare_all (Prototype_Readings.first_use_only \<^context>)
  "readings_redesign_3_3.txt"
 [\<open>xs @ ys = [] \<and> hd xs mod 2 = 0 \<and> sqrt (hd ys) = 2\<close>,
  \<open>x = y \<and> x mod 2 = 0 \<and> y \<le> r\<close>,
  \<open>even y \<and> z = n0 + y * pi\<close>,
  \<open>even y \<and> z = y * pi + n0\<close>,
  \<open>even y \<and> z = y * pi \<and> n0 = y\<close>,
  \<open>even y \<and> z = y * pi \<and> y = n0\<close>,
  \<open>even y \<and> z = y * pi \<and> [n0] = [y]\<close>,
  \<open>even y \<and> z = y * pi \<and> [y] = [n0]\<close>,
  \<open>even y \<and> z = y * pi \<and> c3fn y\<close>,
  \<open>even y \<and> S = {r, n0, y}\<close>,
  \<open>even y \<and> S = {y, n0, r}\<close>,
  \<open>ln y > 0 \<and> S = {n0, y}\<close>,
  \<open>ln y > 0 \<and> S = {y, n0}\<close>,
  \<open>x \<in> {n0, 1 / 2}\<close>,
  \<open>x \<in> {1 / 2, n0}\<close>,
  \<open>S = {n0, 1 / 2}\<close>,
  \<open>x = y \<and> x mod 2 = 0 \<and> sqrt y = 2 \<and> n0 \<le> y\<close>,
  \<open>x = y \<and> x mod 2 = 0 \<and> sqrt y = 2 \<and> y \<le> n0\<close>,
  \<open>x mod 2 = 0 \<and> sqrt x = 2 \<and> x \<le> n0\<close>,
  \<open>x mod 2 = 0 \<and> sqrt x = 2 \<and> n0 \<le> x\<close>,
  \<open>even y \<and> z = y + r \<and> n0 \<le> y\<close>,
  \<open>even y \<and> z = y + r \<and> y \<le> n0\<close>,
  \<open>on_ps {(x, n0)} \<and> z = x * n0\<close>,
  \<open>even u \<and> on_pp (u, v) \<and> z = v + n0\<close>,
  \<open>even u \<and> sqrt u = 2 \<and> on_pp (u, v) \<and> z = v + n0\<close>,
  \<open>x mod 2 = 0 \<and> rc (mkc x) \<and> i0 = x \<and> x \<le> n0\<close>,
  \<open>even y \<and> on_rs {y} \<and> on_i y \<and> z = y * n0\<close>,
  \<open>x mod 2 = 0 \<and> sqrt x = 2 \<and> i0 = x \<and> x \<le> n0\<close>]
\<close>

end

end
