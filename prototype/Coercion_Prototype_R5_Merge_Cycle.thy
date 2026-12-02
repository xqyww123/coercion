theory Coercion_Prototype_R5_Merge_Cycle
  imports Coercion_Prototype_Test2
begin

text \<open>Merges of two parameters that close a cycle of constraints without adding a constraint,
  and the counters of the parameters above a merge.\<close>

typedecl 'a bx
typedecl 'a ln
typedecl 'a tp
typedecl 'a ogrp
typedecl m0

consts
  l2b :: "'a ln \<Rightarrow> 'a bx"
  bx2tp :: "'a bx \<Rightarrow> 'a tp"
  o2g :: "'a ogrp \<Rightarrow> 'a grp"
  m0m :: "m0 \<Rightarrow> mid"
  fx :: "('z \<Rightarrow> 'z) \<Rightarrow> 'z"
  cbx :: "'a \<Rightarrow> 'a bx"
  unbx :: "'c bx \<Rightarrow> 'c"
  g2 :: "bool \<Rightarrow> 'w \<Rightarrow> 'w"
  fcx :: "complex \<Rightarrow> bool"
  qqg :: "'b grp \<Rightarrow> 'b \<Rightarrow> 'b"
  selg :: "'c grp \<Rightarrow> 'c"
  appw :: "('w \<Rightarrow> bool) \<Rightarrow> 'w \<Rightarrow> 'w"
  on_mid :: "mid \<Rightarrow> bool"
  mkbx2 :: "'a \<Rightarrow> ('a \<Rightarrow> bool) \<Rightarrow> 'a bx"
  on_r :: "real \<Rightarrow> bool"

declare [[coercion l2b, xcoercion l2b]]
declare [[coercion bx2tp, xcoercion bx2tp]]
declare [[coercion o2g, xcoercion o2g]]
declare [[coercion m0m, xcoercion m0m]]

context
  fixes n0 :: nat
begin

ML_val \<open>
Prototype_Readings.compare_all \<^context> "readings_r5_merge_cycle.txt"
 [\<open>sqrt (fx (\<lambda>u. g2 (fcx u) (unbx (id (cbx u)))))\<close>,
  \<open>on_big (qqg (id G) (appw on_mid (selg G)))\<close>,
  \<open>on_r (id (unbx (id (mkbx2 (id n0) (\<lambda>v. on_r (id v))))))\<close>]
\<close>

end

end
