theory Coercion_Prototype_Main
  imports Main
begin

text \<open>The tests of the coercion inference on \<open>Main\<close>, which declares no map function.\<close>

declare [[coercion_enabled]]

ML_file \<open>../Tests/prototype_readings.ML\<close>

end
