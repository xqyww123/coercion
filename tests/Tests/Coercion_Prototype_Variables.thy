theory Coercion_Prototype_Variables
  imports Coercion_Prototype_Test
begin

text \<open>A variable without a written type next to a typed term in the branches of a conditional:
  C0 gives the variable the type of its first use, as stock does; at a branch, that is the least
  type above the typed branch.  (The text is from the session of concept's notation,
  2026-12-01.)\<close>

context
  fixes G :: "'a grp" and M :: "'a mon" and b :: bool
begin

ML_val \<open>
Prototype_Readings.compare_all \<^context> "readings_variables.txt"
 [\<open>M = H \<and> units (if b then H else G) = {}\<close>,
  \<open>H = M \<and> units (if b then H else G) = {}\<close>,
  \<open>units (if b then H else G) = {} \<and> M = H\<close>,
  \<open>units (if b then G else H) = {}\<close>]
\<close>

end

end
