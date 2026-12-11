theory Coercion_Prototype_R4_Definition
  imports Coercion_Prototype_R4_CM
  options [coercion_legacy = false]
begin

text \<open>The definition of \<open>Coercion_Prototype_R4_CM\<close> read by the engine, which the header option of
  this theory selects (10.2).  The definition is read by its command, where no setting of the
  solver reaches: it is read once, by the default solver.  The switch
  \<open>Coercion_Inference.first_use\<close> is set on the theory around the command: off for \<open>f_new\<close>, on
  for \<open>f_new_first_use\<close>.\<close>

setup \<open>Config.put_global Coercion_Inference.first_use false\<close>

definition f_new :: "real \<Rightarrow> real" where "f_new (x::real) = x + c0"

setup \<open>Config.put_global Coercion_Inference.first_use true\<close>

definition f_new_first_use :: "real \<Rightarrow> real" where "f_new_first_use (x::real) = x + c0"

setup \<open>Config.restore_global Coercion_Inference.first_use \<^theory>\<open>Coercion_Prototype_R4_CM\<close>\<close>

ML_val \<open>
\<^assert> (not (Config.get \<^context> Coercion_Inference.coercion_legacy));
Prototype_Readings.recorded_once \<^context> "readings_r4_definition.txt" (fn ctxt =>
  (map (Syntax.string_of_term ctxt o Thm.prop_of)
    [@{thm f_stock_def},
     if Config.get ctxt Coercion_Inference.first_use then @{thm f_new_first_use_def}
     else @{thm f_new_def}],
   []))
\<close>

end
