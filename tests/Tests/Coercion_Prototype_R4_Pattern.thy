theory Coercion_Prototype_R4_Pattern
  imports Coercion_Prototype_Test
begin

context
  fixes G K :: "'a grp" and M :: "'a mon" and Gs :: "'a grp list"
    and g :: "real \<Rightarrow> real" and ns :: "nat list"
begin
ML_val \<open>
Prototype_Readings.compare_pattern_all \<^context> "readings_r4_pattern.txt"
 [\<open>(\<lambda>H. units H = {} \<longrightarrow> H = K) K\<close>,
  \<open>map (\<lambda>H :: 'a mon. units H = {}) Gs\<close>,
  \<open>map units [G]\<close>, \<open>units ` {G}\<close>, \<open>[M, G]\<close>, \<open>map g ns\<close>, \<open>\<lambda>H :: 'a grp. units H\<close>]
\<close>
end

end
