theory Coercion_Prototype_Merge_Base
  imports Coercion_Prototype_Test
begin

text \<open>Types for a coercion path that only a theory merge completes.\<close>

typedecl ta
typedecl tb
typedecl tc
typedecl 'a pa
typedecl 'a pb
typedecl 'a pc
consts
  a2b :: "ta \<Rightarrow> tb"
  b2c :: "tb \<Rightarrow> tc"
  on_c :: "tc \<Rightarrow> bool"
  pa2b :: "'a pa \<Rightarrow> 'a pb"
  pb2c :: "'a pb \<Rightarrow> 'a pc"
  on_pc :: "nat pc \<Rightarrow> bool"

end
