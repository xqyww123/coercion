theory Coercion_Redesign_Binders
  imports Coercion_Redesign
begin

text \<open>A bound variable whose binder context is the result of an inner application at an invariant
  place (\<open>\<forall>x\<in>set ns\<close>) takes that context's type as its first-use type: at the slot of the
  abstraction, the waiting equalities at invariant places that reach the slot are made first
  (MLML \<^verbatim>\<open>stage3/redesign/mechanism/IMPL_REPORT.md\<close> 2.1 and 7).  The record shows the first-use
  types taken.  An untyped binder context reaches the bound variable only when its binder's
  application has been read, so both orders of the body read alike.\<close>

context
  fixes xss :: "nat list list" and ns :: "nat list" and rs :: "real list" and n0 :: nat
    and ps :: "(int \<times> int) list" and l0 :: int
begin

ML_val \<open>
Prototype_Readings.compare_all (Prototype_Readings.first_use_only \<^context>)
  "readings_redesign_binders.txt"
 [\<open>\<forall>xs\<in>set xss. sqrt (hd xs) > 0\<close>,
  \<open>\<forall>x\<in>set ns. sqrt (x - 1) \<ge> 0\<close>,
  \<open>\<forall>x\<in>set rs. x = n0\<close>,
  \<open>(\<forall>x\<in>set ns. sqrt (x - 1) \<ge> 0) \<and> y = n0\<close>,
  \<open>on_real d \<and> (\<forall>p\<in>set ps. l0 - d \<le> fst p \<and> fst p \<le> l0 + d)\<close>,
  \<open>let x = y in sqrt x + (y + n0)\<close>,
  \<open>let x = y in (y + n0) + sqrt x\<close>,
  \<open>(\<lambda>x. sqrt x + (y + n0)) y\<close>,
  \<open>(\<lambda>x. (y + n0) + sqrt x) y\<close>]
\<close>

end

end
