theory Coercion_Prototype_Merge
  imports Coercion_Prototype_Merge_A Coercion_Prototype_Merge_B
begin

text \<open>Each parent declares one half of a path; the composite exists only after the merge.\<close>

context
  fixes a :: ta and c :: tc and A :: "'a pa" and C :: "'a pc" and As :: "nat pa list"
begin

ML_val \<open>
Prototype_Readings.compare_all \<^context> "readings_merge.txt"
 [\<open>a = c\<close>, \<open>c = a\<close>, \<open>on_c a\<close>, \<open>x = a \<and> on_c x\<close>, \<open>A = C\<close>, \<open>map on_pc As\<close>, \<open>[C, A]\<close>]
\<close>

end

end
