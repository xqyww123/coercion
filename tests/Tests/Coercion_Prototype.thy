theory Coercion_Prototype
  imports Complex_Main
begin

text \<open>The tests of the coercion inference (\<open>Tools/coercion_inference.ML\<close>) on \<open>Complex_Main\<close>,
  ported from its user-space prototype (stage 0 of \<open>ai-artifacts/COERCION_PLAN.md\<close>).  The
  engine reads a text under \<open>coercion_legacy = false\<close>, the original inference under \<open>true\<close>;
  both read the coercion data of \<open>Tools/subtyping.ML\<close>, which holds the declarations of
  \<open>Main\<close> and \<open>Complex_Main\<close>.  The theory names are the prototype's: the recorded readings
  name constants by them.\<close>

end
