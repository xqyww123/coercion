theory Coercion_Cycle_Base
  imports Coercion_Prototype_Test
begin

text \<open>Types for coercions that a theory merge puts on a cycle (section 6 of the plan).  Two
  groups: \<open>ca\<close> and \<open>cb\<close> with the source \<open>cz\<close>, which sorts after \<open>cb\<close>; \<open>cp\<close> and \<open>cr\<close> with
  the source \<open>cq\<close>, which sorts before \<open>cr\<close>.  On such data the original's later declarations
  succeed in the first group and raise an ML exception in the second (4.3 item 20).\<close>

typedecl ca
typedecl cb
typedecl cz
typedecl ce
typedecl cp
typedecl cq
typedecl cr
typedecl cs
consts
  ca_cb :: "ca \<Rightarrow> cb"
  cb_ca :: "cb \<Rightarrow> ca"
  cz_ca :: "cz \<Rightarrow> ca"
  cb_ce :: "cb \<Rightarrow> ce"
  cp_cr :: "cp \<Rightarrow> cr"
  cr_cp :: "cr \<Rightarrow> cp"
  cq_cp :: "cq \<Rightarrow> cp"
  cr_cs :: "cr \<Rightarrow> cs"
  on_ca :: "ca \<Rightarrow> bool"
  on_cb :: "cb \<Rightarrow> bool"
  on_ce :: "ce \<Rightarrow> bool"
  on_cp :: "cp \<Rightarrow> bool"
  on_cr :: "cr \<Rightarrow> bool"

declare [[coercion cz_ca]]
declare [[coercion cq_cp]]

end
