theory Coercion_Prototype_Main
  imports Main
begin

ML_file \<open>coercion_prototype.ML\<close>

declare [[coercion_enabled]]
declare [[xcoercion_args case_guard - + -]]
declare [[xcoercion_args case_cons - -]]
declare [[xcoercion_args case_abs -]]
declare [[xcoercion_args case_elem - +]]
declare [[xcoercion_args NO_MATCH - -]]

ML_file \<open>prototype_readings.ML\<close>

end
