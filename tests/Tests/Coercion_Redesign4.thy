theory Coercion_Redesign4
  imports Coercion_Redesign3
begin

text \<open>Texts that decide the rules by which first use types an untyped variable (the pass, C0 by
  its test, no check after its steps), from the probes of the redesign: each list is read with
  the switch \<open>Coercion_Inference.first_use\<close> on, under every setting of the solver, and compared
  with its record \<open>readings_redesign_4_k.first_use.txt\<close>.  Where the order of operands is the
  point, both orders are texts of their own.\<close>

text \<open>The texts of the focused re-review (MLML \<^verbatim>\<open>stage3/redesign/review3/RULINGS.md\<close>).\<close>

datatype c4t = C4a | C4b | C4c

consts
  c4keep :: "'a \<Rightarrow> 'a"
  c3dup :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<times> 'a"

declare [[coercion_args c4keep -]]

context
  fixes An :: "nat set" and n0 :: nat and m0 :: nat
    and i0 :: int and r :: real and ns :: "nat list" and rs :: "real list"
    and cf :: "nat \<Rightarrow> int" and hh :: "nat \<Rightarrow> real" and bb :: bool and oo :: "nat option"
    and t3 :: c4t and fi :: "nat \<Rightarrow> int" and fr :: "real \<Rightarrow> real" and np :: "nat \<times> nat"
begin

text \<open>M. Ruling 1: the branches of a case are operands of one application.\<close>

ML_val \<open>
Prototype_Readings.compare_all (Prototype_Readings.first_use_only \<^context>)
  "readings_redesign_4_1.txt"
 [\<open>(case oo of None \<Rightarrow> ns | Some a \<Rightarrow> rs) = ys\<close>,
  \<open>(case oo of None \<Rightarrow> rs | Some a \<Rightarrow> ns) = ys\<close>,
  \<open>(case oo of None \<Rightarrow> n0 | Some a \<Rightarrow> r) = z\<close>,
  \<open>(case oo of None \<Rightarrow> r | Some a \<Rightarrow> n0) = z\<close>,
  \<open>z = (case oo of None \<Rightarrow> x + n0 | Some a \<Rightarrow> r)\<close>,
  \<open>z = (case oo of None \<Rightarrow> r | Some a \<Rightarrow> x + n0)\<close>,
  \<open>(case bb of True \<Rightarrow> ns | False \<Rightarrow> rs) = ys\<close>,
  \<open>(case bb of True \<Rightarrow> rs | False \<Rightarrow> ns) = ys\<close>,
  \<open>(case oo of Some a \<Rightarrow> ns | None \<Rightarrow> rs) = ys\<close>,
  \<open>(case oo of Some a \<Rightarrow> rs | None \<Rightarrow> ns) = ys\<close>,
  \<open>(case t3 of C4a \<Rightarrow> n0 | C4b \<Rightarrow> i0 | C4c \<Rightarrow> r) = z\<close>,
  \<open>(case t3 of C4a \<Rightarrow> r | C4b \<Rightarrow> n0 | C4c \<Rightarrow> i0) = z\<close>,
  \<open>(case t3 of C4a \<Rightarrow> i0 | C4b \<Rightarrow> r | C4c \<Rightarrow> n0) = z\<close>,
  \<open>(case t3 of C4a \<Rightarrow> x | C4b \<Rightarrow> n0 | C4c \<Rightarrow> r) = z\<close>,
  \<open>(case t3 of C4a \<Rightarrow> r | C4b \<Rightarrow> n0 | C4c \<Rightarrow> x) = z\<close>,
  \<open>(case oo of None \<Rightarrow> r | Some a \<Rightarrow> x + n0) = z\<close>,
  \<open>(case oo of None \<Rightarrow> x + n0 | Some a \<Rightarrow> r) = z\<close>,
  \<open>(case oo of None \<Rightarrow> r | Some a \<Rightarrow> a + x) = z\<close>,
  \<open>z = c4keep (x + n0) + r\<close>,
  \<open>z = r + c4keep (x + n0)\<close>,
  \<open>c4keep (x + n0) = r\<close>,
  \<open>case np of (x, z) \<Rightarrow> 0 \<le> sqrt (x - z)\<close>]
\<close>

text \<open>N. Rulings 4, 6 and 8: function argument types.  Ruling 5: the pair with one parameter.\<close>

ML_val \<open>
Prototype_Readings.compare_all (Prototype_Readings.first_use_only \<^context>)
  "readings_redesign_4_2.txt"
 [\<open>g = (if bb then c3fn else on_real)\<close>,
  \<open>g = (if bb then on_real else c3fn)\<close>,
  \<open>g = (if bb then fi else fr)\<close>,
  \<open>g = (if bb then fr else fi)\<close>,
  \<open>x \<in> {c3fn, on_real}\<close>,
  \<open>x \<in> {on_real, c3fn}\<close>,
  \<open>S = {c3fn, on_real}\<close>,
  \<open>S = {on_real, c3fn}\<close>,
  \<open>x = (if bb then Some c3fn else Some on_real)\<close>,
  \<open>x = (if bb then Some on_real else Some c3fn)\<close>,
  \<open>xs = [on_real, g, c3fn]\<close>,
  \<open>xs = [c3fn, g, on_real]\<close>,
  \<open>xs = [g, on_real, c3fn]\<close>,
  \<open>xs = [g, c3fn, on_real]\<close>,
  \<open>g = (if bb then (if bb then c3fn else on_real) else c3fn)\<close>,
  \<open>g = (if bb then (if bb then on_real else c3fn) else on_real)\<close>,
  \<open>c3cg on_real g c3fn\<close>,
  \<open>c3cg c3fn g on_real\<close>,
  \<open>c3dup n0 x = (r, r)\<close>,
  \<open>(r, r) = c3dup n0 x\<close>]
\<close>

text \<open>O. Ruling 7: a parameter that gives no type, at a position whose type has one parameter
  twice.\<close>

ML_val \<open>
Prototype_Readings.compare_all (Prototype_Readings.first_use_only \<^context>)
  "readings_redesign_4_3.txt"
 [\<open>even y \<and> n0 = y * pi\<close>,
  \<open>even y \<and> (n0, y * pi) \<in> Id\<close>,
  \<open>even y \<and> (y * pi, n0) \<in> Id\<close>,
  \<open>even y \<and> case_prod (=) (n0, y * pi)\<close>,
  \<open>even y \<and> case_prod (=) (y * pi, n0)\<close>,
  \<open>even y \<and> (n0, y * pi) \<in> R\<^sup>*\<close>,
  \<open>even y \<and> (y * pi, n0) \<in> R\<^sup>*\<close>,
  \<open>even y \<and> (x, y * pi) \<in> Id \<and> x = n0\<close>,
  \<open>even y \<and> z = y * pi \<and> fst (y, n0) = n0\<close>,
  \<open>(n0, x) \<in> Id \<and> x = r\<close>,
  \<open>case_prod (=) (x, r)\<close>,
  \<open>(x, r) \<in> R\<^sup>*\<close>]
\<close>

end

end
