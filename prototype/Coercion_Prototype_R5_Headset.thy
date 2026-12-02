theory Coercion_Prototype_R5_Headset
  imports Coercion_Prototype_Test2
begin

text \<open>Texts without a reading on which the heads below the typed upper bounds of a parameter,
  as the definition gives them, grow after a choice step.\<close>

typedecl topx
consts
  b2topx :: "big \<Rightarrow> topx"
  pick :: "'a grp \<Rightarrow> 'a \<Rightarrow> 'a"
declare [[coercion b2topx, xcoercion b2topx]]

context
  fixes c :: small and b :: bool and Gb :: "big grp"
begin

ML_val \<open>
Prototype_Readings.compare_all \<^context> "readings_r5_headset.txt"
 [\<open>on_other (id (if b then w else c))\<close>,
  \<open>on_other (id (pick H w)) \<and> H = Gb\<close>]
\<close>

end

end
