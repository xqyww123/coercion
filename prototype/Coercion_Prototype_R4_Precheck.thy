theory Coercion_Prototype_R4_Precheck
  imports Coercion_Prototype_Test
begin

typedecl point
typedecl 'a C
consts
  pt :: "point \<Rightarrow> point set"
  gp :: "point \<Rightarrow> bool"
  cl :: "'a C \<Rightarrow> 'a C list"
  fC :: "nat C \<Rightarrow> bool"
declare [[coercion pt, xcoercion pt]]
declare [[coercion cl, xcoercion cl]]

ML_val \<open>
Prototype_Readings.compare_all \<^context> "readings_r4_precheck.txt"
 [\<open>x1 = {x1} \<and> gp x1\<close>, \<open>gp x1 \<and> x1 = {x1}\<close>,
  \<open>x2 = [x2] \<and> fC x2\<close>, \<open>fC x2 \<and> x2 = [x2]\<close>]
\<close>

end
