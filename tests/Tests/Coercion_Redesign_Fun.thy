theory Coercion_Redesign_Fun
  imports Coercion_Redesign
begin

text \<open>Texts that decide the rules by which first use types an untyped variable (the pass, C0 by
  its test, no check after its steps), from the probes of the redesign: each list is read with
  the switch \<open>Coercion_Inference.first_use\<close> on, under every setting of the solver, and compared
  with its record \<open>readings_redesign_fun_k.first_use.txt\<close>.  Where the order of operands is the
  point, both orders are texts of their own.\<close>

text \<open>With a coercion into fun: the waiting operators of plan 7.6.\<close>

typedecl 'a msr
typedecl 'a pm

consts
  em :: "'a msr \<Rightarrow> 'a set \<Rightarrow> real"
  pm2m :: "'a pm \<Rightarrow> 'a msr"
  msets :: "'a msr \<Rightarrow> 'a set set"

declare [[coercion em]] [[coercion pm2m]]

context
  fixes A :: "'a set" and n0 :: nat and r :: real
begin

ML_val \<open>
Prototype_Readings.compare_all (Prototype_Readings.first_use_only \<^context>)
  "readings_redesign_fun_1.txt"
 [\<open>M B = 0 \<Longrightarrow> B \<in> msets M\<close>,
  \<open>B \<in> msets M \<Longrightarrow> M B = 0\<close>,
  \<open>sqrt (f i) = 2 \<and> f i \<le> card A\<close>,
  \<open>c = 2 * pi * \<i>\<close>,
  \<open>x \<le> card A \<and> sqrt x = 2\<close>]
\<close>

end

end
