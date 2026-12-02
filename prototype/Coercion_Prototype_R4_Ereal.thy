theory Coercion_Prototype_R4_Ereal
  imports Coercion_Prototype_Test "HOL-Library.Extended_Real"
begin

declare [[xcoercion "enat :: nat \<Rightarrow> enat"]]
declare [[xcoercion "ereal :: real \<Rightarrow> ereal"]]
declare [[xcoercion "ereal_of_enat :: enat \<Rightarrow> ereal"]]
declare [[xcoercion "(\<lambda>n. ereal (real n)) :: nat \<Rightarrow> ereal"]]

consts
  fx :: "complex \<Rightarrow> bool"
  fy :: "ereal \<Rightarrow> bool"

ML_val \<open>
Prototype_Readings.compare_all \<^context> "readings_r4_ereal.txt"
 [\<open>fx x0 \<and> fy y0 \<and> x0 = y0\<close>, \<open>fx x0 \<and> fy y0 \<and> (x0::real) = y0\<close>]
\<close>

end
