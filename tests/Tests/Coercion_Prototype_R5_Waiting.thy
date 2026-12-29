theory Coercion_Prototype_R5_Waiting
  imports Coercion_Prototype_Test2
begin

text \<open>Events that remove waiting roots without changing a constraint (\<open>em\<close>, declared in
  \<open>Coercion_Prototype_Test2\<close>, is a coercion into \<open>fun\<close>): an operator without a written type
  becomes a function, by its first use (C0) or, in the last text, by a choice step, and the parts
  that waited for it must be served after it.
  The counts of the last text show that a waiting root that occurs in no constraint waits.\<close>

consts
  P_real :: "real \<Rightarrow> bool"
  gnb :: "(nat \<Rightarrow> bool) \<Rightarrow> bool"

context
  fixes n0 n k :: nat and r :: real and x0 y0 k0 :: nat
begin

ML_val \<open>
Prototype_Readings.compare_all \<^context> "readings_r5_waiting.txt"
 [\<open>f x \<and> P_real x \<and> x = n0\<close>,
  \<open>f n + k = r\<close>,
  \<open>h y + n = r\<close>,
  \<open>f x \<and> gnb f \<and> P_real n0\<close>,
  \<open>undefined x0 y0 = k0 \<and> P_real n0\<close>]
\<close>

ML_val \<open>
Prototype_Readings.compare_counts \<^context> "readings_r5_waiting_counts.txt"
 [\<open>undefined x0 y0 = k0 \<and> P_real n0\<close>]
\<close>

end

end
