theory Coercion_Cycle_Below
  imports Coercion_Cycle Coercion_Prototype_Merge
begin

text \<open>Below the theory whose merge formed the cycles: this merge puts no further coercion on a
  cycle and does not warn.  After one coercion of a cycle is deleted, the engine uses the other
  again; the cycle of \<open>cp\<close> and \<open>cr\<close> stays.\<close>

ML_val \<open>
let val coes_of = Subtyping.coes_of o Proof_Context.init_global in
  \<^assert>
    (is_none
      (Subtyping.merge_warning
        (coes_of \<^theory>\<open>Coercion_Cycle\<close>, coes_of \<^theory>\<open>Coercion_Prototype_Merge\<close>)
        (coes_of \<^theory>)))
end
\<close>

declare [[coercion_delete cb_ca]]

context
  fixes x :: ca and y :: cb and z :: cz and p :: cp and q :: cq
begin

ML_val \<open>
Prototype_Readings.compare_all \<^context> "readings_cycle_below.txt"
 [\<open>on_cb x\<close>, \<open>on_cb z\<close>, \<open>on_ca y\<close>, \<open>on_ce x\<close>, \<open>on_cr p\<close>, \<open>on_cr q\<close>]
\<close>

end

end
