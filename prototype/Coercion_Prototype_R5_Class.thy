theory Coercion_Prototype_R5_Class
  imports Coercion_Prototype_Test
begin

text \<open>The class of the error of a round in which two selected parameters fail, in both orders
  of the text.\<close>

typedecl pa
typedecl pb
typedecl qa
typedecl qb
consts
  qa2pa :: "qa \<Rightarrow> pa"
  qb2pb :: "qb \<Rightarrow> pb"
  fpa :: "pa \<Rightarrow> bool"
  fpb :: "pb \<Rightarrow> bool"
  fcz :: "complex \<Rightarrow> bool"
declare [[coercion qa2pa, xcoercion qa2pa]]
declare [[coercion qb2pb, xcoercion qb2pb]]

ML_val \<open>
Prototype_Readings.compare_all \<^context> "readings_r5_class.txt"
 [\<open>z < 1 \<and> fcz z \<and> fpa x \<and> fpb x\<close>,
  \<open>fpa x \<and> fpb x \<and> z < 1 \<and> fcz z\<close>]
\<close>

end
