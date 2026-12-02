theory Coercion_Prototype
  imports Complex_Main
begin

text \<open>The user-space prototype of the coercion inference (stage 0a of
  \<^file>\<open>../ai-artifacts/COERCION_PLAN.md\<close>): a check at stage -101, active under
  \<open>coercion_prototype\<close> where \<open>coercion_enabled\<close> holds; stock's check at -100 then does
  nothing for the batch.\<close>

ML_file \<open>coercion_prototype.ML\<close>

text \<open>Stock does not export its coercion data, so the prototype keeps its own
  (attributes \<open>xcoercion\<close>, \<open>xcoercion_map\<close>, \<open>xcoercion_args\<close>).
  These are the declarations of \<open>Main\<close> and \<open>Complex_Main\<close>, in their order
  (\<^file>\<open>~~/src/HOL/Ctr_Sugar.thy\<close>, \<^file>\<open>~~/src/HOL/HOL.thy\<close>,
  \<^file>\<open>~~/src/HOL/Real.thy\<close>, \<^file>\<open>~~/src/HOL/Complex.thy\<close>).\<close>

declare [[xcoercion_args case_guard - + -]]
declare [[xcoercion_args case_cons - -]]
declare [[xcoercion_args case_abs -]]
declare [[xcoercion_args case_elem - +]]
declare [[xcoercion_args NO_MATCH - -]]

declare [[xcoercion "of_nat :: nat \<Rightarrow> int"]]
declare [[xcoercion "of_nat :: nat \<Rightarrow> real"]]
declare [[xcoercion "of_int :: int \<Rightarrow> real"]]

declare [[xcoercion_map map]]
declare [[xcoercion_map "\<lambda>f g h x. g (h (f x))"]]
declare [[xcoercion_map "\<lambda>f g (x,y). (f x, g y)"]]

declare [[xcoercion "of_real :: real \<Rightarrow> complex"]]
declare [[xcoercion "of_rat :: rat \<Rightarrow> complex"]]
declare [[xcoercion "of_int :: int \<Rightarrow> complex"]]
declare [[xcoercion "of_nat :: nat \<Rightarrow> complex"]]

end
