theory Coercion_Cycle
  imports Coercion_Cycle_A Coercion_Cycle_B Coercion_Cycle_B2
begin

text \<open>The first parent declares one direction between \<open>ca\<close> and \<open>cb\<close> and between \<open>cp\<close> and
  \<open>cr\<close>, the second the other direction of the first pair, the third that of the second pair:
  the merge puts these four coercions on cycles.  The merge warns; the engine does not use the four
  and reads the rest as before; the original inference reads as it does without the patch.\<close>

text \<open>The warnings of this merge.  The data of the parents are merged one after the other: each
  step names the coercions of the cycles that it forms.\<close>

ML_val \<open>
let
  val coes_of = Subtyping.coes_of o Proof_Context.init_global;
  val (a, b, b2) =
    (coes_of \<^theory>\<open>Coercion_Cycle_A\<close>, coes_of \<^theory>\<open>Coercion_Cycle_B\<close>,
      coes_of \<^theory>\<open>Coercion_Cycle_B2\<close>);
  val ab = Symreltab.merge (K true) (a, b);
  fun lines step warning =
    ("the warning of the " ^ step ^ " step") ::
      (case warning of SOME text => map (prefix "  ") (split_lines text) | NONE => ["  none"]);
in
  Prototype_Readings.recorded_once \<^context> "readings_cycle_warning.txt" (fn _ =>
    (lines "first" (Subtyping.merge_warning (a, b) ab) @
      lines "second" (Subtyping.merge_warning (ab, b2) (coes_of \<^theory>)),
     []))
end
\<close>

context
  fixes x :: ca and y :: cb and z :: cz and p :: cp and q :: cq and r :: cr and k :: nat
begin

ML_val \<open>
Prototype_Readings.compare_all \<^context> "readings_cycle.txt"
 [\<open>on_cb x\<close>, \<open>on_ca y\<close>, \<open>x = y\<close>, \<open>on_cb z\<close>, \<open>on_ca z\<close>,
  \<open>on_cr p\<close>, \<open>on_cp r\<close>, \<open>on_cr q\<close>, \<open>on_cp q\<close>, \<open>sqrt k = 2\<close>]
\<close>

end

text \<open>A later declaration.  The composite from \<open>cq\<close> to \<open>cs\<close> cannot be derived: an error, where
  the original raises \<open>Empty\<close>.  The declaration of \<open>cb_ce\<close> succeeds as in the original.\<close>

ML_val \<open>
let
  val declared =
    Exn.result (Context.proof_map (Subtyping.add_coercion \<^term>\<open>cr_cs\<close>)) \<^context>;
in
  Prototype_Readings.recorded_once \<^context> "readings_cycle_declaration.txt" (fn _ =>
    ("declare [[coercion cr_cs]]" ::
      (case declared of
        Exn.Res _ => ["  accepted"]
      | Exn.Exn (ERROR msg) => map (prefix "  ") (split_lines msg)
      | Exn.Exn exn => ["  EXCEPTION " ^ Runtime.exn_message exn]),
     []))
end
\<close>

declare [[coercion cb_ce]]

context
  fixes x :: ca and y :: cb and z :: cz
begin

ML_val \<open>
Prototype_Readings.compare_all \<^context> "readings_cycle_declared.txt"
 [\<open>on_ce y\<close>, \<open>on_ce x\<close>, \<open>on_ce z\<close>]
\<close>

end

end
