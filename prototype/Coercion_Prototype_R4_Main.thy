theory Coercion_Prototype_R4_Main
  imports Coercion_Prototype_Main
begin

typedecl 'a mon
typedecl 'a grp
consts
  g2m :: "'a grp \<Rightarrow> 'a mon"
  units :: "'a mon \<Rightarrow> 'a set"
declare [[coercion g2m, xcoercion g2m]]

context fixes G :: "'a grp" and M :: "'a mon" and S :: "'a grp set"
begin
ML_val \<open>
Prototype_Readings.compare_all \<^context> "readings_r4_main.txt"
 [\<open>\<lambda>H :: 'a grp. units H\<close>, \<open>[M, G]\<close>, \<open>[G, M]\<close>, \<open>{M, G}\<close>, \<open>map units [G]\<close>,
  \<open>units ` {G}\<close>, \<open>\<forall>H\<in>S. units (H :: 'a mon) = {}\<close>,
  \<open>(\<lambda>H. H) :: 'a grp \<Rightarrow> 'a mon\<close>]
\<close>
end

end
