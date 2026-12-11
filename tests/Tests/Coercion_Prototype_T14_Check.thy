theory Coercion_Prototype_T14_Check
  imports Coercion_Prototype_Test
begin

text \<open>T14 (b) and (c) on texts that no recorded test has.  Each is read by the reference version
  and by the incremental one, once checked against a sweep at every fixpoint and once with every
  round by the sweep; the three results must be the same reading or errors of the same class.
  The first text has two constraints between the same two parameters at its first fixpoint (the
  parameter of \<open>x\<close> below the instance of \<open>+\<close>; \<open>int\<close> has a coercion into it, so
  F5 does not give \<open>x\<close> a type): the counters count constraints, not parameters.
  In the second text C1 selects a parameter with two direct typed lower bounds, the first of them
  the lower one: the candidates of a round are those of a sweep.  Both texts are read with the
  switch \<open>Coercion_Inference.first_use\<close> off and on.\<close>

consts
  pr_real :: "real \<Rightarrow> bool"
  pr_int :: "int \<Rightarrow> bool"

ML_val \<open>
let
  fun read ctxt solver check src =
    Exn.result (fn () =>
      Syntax.read_term
        (ctxt |> Config.put Coercion_Inference.solver solver
          |> Config.put Coercion_Inference.check_mode check)
        (Syntax.implode_input src)) ();
  fun failures ctxt src =
    let val reference = read ctxt "reference" "none" src in
      ["against_sweep", "rounds_by_sweep"] |> map_filter (fn check =>
        let val fast = read ctxt "fast" check src in
          if Prototype_Readings.same_result ctxt (reference, fast) then NONE
          else
            SOME (Input.string_of src ^ ": the incremental version with " ^ check ^ " reads " ^
              (case fast of Exn.Res t => Syntax.string_of_term ctxt t
                | Exn.Exn exn => Runtime.exn_message exn))
        end)
    end;
in
  Prototype_Readings.conclude
    (Prototype_Readings.each_first_use
      (Config.put Coercion_Inference.coercion_legacy false \<^context>) (fn ctxt =>
        maps (failures ctxt) [\<open>pr_real (x + x) \<and> pr_int x\<close>, \<open>(n::nat) = (i::int)\<close>]))
end
\<close>

end
