theory Coercion_Loss_Census3_Ereal
  imports Coercion_Loss_Lib Coercion_Prototype_R4_Ereal
begin

text \<open>For P1, first recorded before it: the variant of census class 1 whose sorted parameter is the
  result type of a function (records L057 to L060), on \<open>Extended_Real\<close> (MLML
  \<^verbatim>\<open>stage3/census3/review/REVIEW.md\<close>, section 4, step 0).\<close>

ML_val \<open>
Prototype_Readings.compare_all \<^context> "readings_census3_ereal.txt"
 [\<open>(g \<longlongrightarrow> \<infinity>) at_top \<and> (g (x::real) :: real) > 0\<close>]
\<close>

end
