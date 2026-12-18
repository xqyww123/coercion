theory Coercion_Redesign5
  imports Coercion_Redesign4
begin

text \<open>Texts that decide the rules by which first use types an untyped variable (the pass, C0 by
  its test, no check after its steps), from the probes of the redesign: each list is read with
  the switch \<open>Coercion_Inference.first_use\<close> on, under every setting of the solver, and compared
  with its record \<open>readings_redesign_5_k.first_use.txt\<close>.  Where the order of operands is the
  point, both orders are texts of their own.\<close>

text \<open>A position whose type has one parameter twice, fed by one operand.\<close>

consts
  c5pp :: "'a \<times> 'a \<Rightarrow> 'a \<Rightarrow> bool"
  c5ff :: "('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> 'a \<Rightarrow> bool"
  c5nr :: "nat \<Rightarrow> real \<Rightarrow> bool"
  c5rn :: "real \<Rightarrow> nat \<Rightarrow> bool"

context
  fixes n0 :: nat and i0 :: int and r :: real and bb :: bool
begin

ML_val \<open>
Prototype_Readings.compare_all (Prototype_Readings.first_use_only \<^context>)
  "readings_redesign_5_1.txt"
 [\<open>c5pp (n0, r) x\<close>,
  \<open>c5pp (r, n0) x\<close>,
  \<open>c5pp (x, n0) r\<close>,
  \<open>c5pp (n0, x) r\<close>,
  \<open>c5pp (n0, r) x \<and> even y \<and> c5pp (y, pi) z\<close>,
  \<open>c5ff c5nr x\<close>,
  \<open>c5ff c5rn x\<close>,
  \<open>(n0, r) \<in> Id\<close>,
  \<open>(r, n0) \<in> Id\<close>,
  \<open>(x, n0) \<in> Id \<and> x = y\<close>,
  \<open>xs = [n0, x, r]\<close>,
  \<open>xs = [r, x, n0]\<close>]
\<close>

end

text \<open>Review 5: components whose types have arguments, in both orders.\<close>

context
  fixes ns :: "nat list" and rs :: "real list" and fi :: "nat \<Rightarrow> int" and fr :: "real \<Rightarrow> real"
    and on_int :: "int \<Rightarrow> bool" and on_real :: "real \<Rightarrow> bool"
begin

ML_val \<open>
Prototype_Readings.compare_all (Prototype_Readings.first_use_only \<^context>)
  "readings_redesign_5_2.txt"
 [\<open>c5pp (ns, rs) xs\<close>,
  \<open>c5pp (rs, ns) xs\<close>,
  \<open>c5pp (fi, fr) g\<close>,
  \<open>c5pp (fr, fi) g\<close>,
  \<open>c5pp (on_int, on_real) g\<close>,
  \<open>c5pp (on_real, on_int) g\<close>,
  \<open>c5pp ([x], ns) rs\<close>,
  \<open>c5pp (ns, [x]) rs\<close>]
\<close>

end

text \<open>Review 5: two roots with heads that one untyped part or an invariant place equates become one
  parameter, also where their heads are equal, in both orders.\<close>

context
  fixes n0 m0 n1 n2 :: nat and r :: real and bb :: bool
begin

ML_val \<open>
Prototype_Readings.compare_all (Prototype_Readings.first_use_only \<^context>)
  "readings_redesign_5_3.txt"
 [\<open>S = {r, n0, m0, x}\<close>,
  \<open>S = {x, n0, m0, r}\<close>,
  \<open>{n0} \<union> {m0, x} = {r}\<close>,
  \<open>{m0, x} \<union> {n0} = {r}\<close>,
  \<open>(if bb then {n0} else {m0, x}) = {r}\<close>,
  \<open>(if bb then {m0, x} else {n0}) = {r}\<close>,
  \<open>(r, n0) = (y, y)\<close>,
  \<open>(n0, r) = (y, y)\<close>,
  \<open>{(n1, n0)} \<union> {(y, y)} = {(r, n2)}\<close>,
  \<open>{(n1, n0)} \<union> {(y, y)} = {(n2, r)}\<close>]
\<close>

end

text \<open>Review 6, E1 (MLML \<^verbatim>\<open>stage3/redesign/production/review6/JUDGE.md\<close>), and
  \<^verbatim>\<open>stage3/redesign/DECISION_MECHANISM.md\<close> 3.4: each text gives one typing in all orders of
  its set elements, of the branches of its conditionals and of the operands of \<open>=\<close>, \<open>\<union>\<close>, \<open>+\<close>
  and \<open>*\<close>.\<close>

context
  fixes n0 m0 n1 n2 :: nat and r :: real and ns :: "nat list" and rs :: "real list"
begin

ML_val \<open>
Prototype_Readings.same_types_in_all_orders (Prototype_Readings.first_use_only \<^context>)
  "readings_redesign_5_4.txt"
 [\<open>S = {[r], [x], [n0]}\<close>,
  \<open>S = {Some r, Some x, Some n0}\<close>,
  \<open>S = {(r, m0), (x, m0), (n0, m0)}\<close>,
  \<open>S = {rs, [x], ns}\<close>,
  \<open>S = {r, x, n0}\<close>,
  \<open>{[x], ns} = {rs}\<close>,
  \<open>{(x, n0), (m0, n1)} = {(r, n2)}\<close>,
  \<open>{(n1, n0)} \<union> {(y, y)} = {(r, n2)}\<close>,
  \<open>{(n1, n0)} \<union> {(y, y)} = {(n2, r)}\<close>,
  \<open>({(x, n0)} \<union> Id) \<union> {(m0, r)} = S\<close>,
  \<open>even y \<and> S = {y + r, r, x}\<close>,
  \<open>S = {y, x, r, x + n0}\<close>]
\<close>

end

end
