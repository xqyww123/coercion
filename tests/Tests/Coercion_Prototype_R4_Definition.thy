theory Coercion_Prototype_R4_Definition
  imports Coercion_Prototype_R4_CM
  options [coercion_legacy = false]
begin

text \<open>The definition of \<open>Coercion_Prototype_R4_CM\<close> read by the engine: the header option applies
  to the body of this theory only (10.2).\<close>

definition f_new :: "real \<Rightarrow> real" where "f_new (x::real) = x + c0"

ML_val \<open>
Prototype_Readings.check_lines \<^context> "readings_r4_definition.txt"
 (map (Syntax.string_of_term \<^context> o Thm.prop_of) [@{thm f_stock_def}, @{thm f_new_def}])
\<close>

end
