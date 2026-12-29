theory Coercion_Prototype_R4_Definition
  imports Coercion_Prototype_R4_CM
begin

text \<open>The definition of \<open>Coercion_Prototype_R4_CM\<close> read by the engine, the default (10.2): the
  assertion checks the shipped default (a build under \<open>coercion_legacy = true\<close> fails here), and
  that the header option of \<open>Coercion_Prototype_R4_CM\<close> does not reach this theory.  The definition
  is read by its command, where no setting of the solver reaches: it is read once, by the default
  solver.\<close>

definition f_new :: "real \<Rightarrow> real" where "f_new (x::real) = x + c0"

ML_val \<open>
\<^assert> (not (Config.get \<^context> Coercion_Inference.coercion_legacy));
Prototype_Readings.recorded_once \<^context> "readings_r4_definition.txt" (fn ctxt =>
  (map (Syntax.string_of_term ctxt o Thm.prop_of) [@{thm f_stock_def}, @{thm f_new_def}], []))
\<close>

end
