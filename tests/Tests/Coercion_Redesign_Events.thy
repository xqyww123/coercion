theory Coercion_Redesign_Events
  imports Coercion_Redesign_Fun
begin

text \<open>The first-use pass on applications of \<open>cc\<close>, a constant at whose arguments no coercion may
  be inserted: in \<open>cc n0\<close> the only point whose position has a parameter is the obligation around
  the operator, whose type is a parameter (\<open>em\<close> is a coercion into fun).  An application in which
  such a point lies is entered and left by the pass (MLML \<^verbatim>\<open>stage3/redesign/DECISION.md\<close> 1.2),
  so the count "applications entered or left by first-use passes" includes \<open>cc n0\<close> (MLML
  \<^verbatim>\<open>stage3/precommit_review/JUDGE.md\<close>, R1.7 and E3).  Ordinary type inference reads E3's texts
  as they stand, so each takes the conjunct \<open>r \<le> card B\<close>, which needs a coercion and brings
  the engine in.  The readings, under every setting of the solver, and the operation counts,
  under the default solver, each with the switch \<open>Coercion_Inference.first_use\<close> on.\<close>

consts cc :: "'a"

declare [[coercion_args cc -]]

context
  fixes n0 :: nat and r :: real
begin

ML_val \<open>
let
  val ctxt = Prototype_Readings.first_use_only \<^context>;
  val srcs =
    [\<open>sqrt (cc n0) = 2 \<and> r \<le> card B\<close>, \<open>cc n0 + r = x \<and> r \<le> card B\<close>,
     \<open>x = cc n0 \<and> sqrt x = 2 \<and> r \<le> card B\<close>, \<open>{cc n0, r} = S \<and> r \<le> card B\<close>];
  fun counts ctxt' src =
    Input.string_of src ::
      map (fn (k, n) => "  " ^ k ^ ": " ^ string_of_int n)
        (Prototype_Readings.solver_counts Coercion_Inference.infer_operation_counts ctxt'
          [Syntax.parse_term ctxt' (Syntax.implode_input src)]);
in
  Prototype_Readings.check_lines ctxt "readings_redesign_events.txt" (fn ctxt' =>
    Prototype_Readings.readings I Prototype_Readings.show ctxt' srcs);
  Prototype_Readings.recorded_once ctxt "readings_redesign_events_counts.txt" (fn ctxt' =>
    (maps (counts ctxt') srcs, []))
end
\<close>

end

end
