theory Coercion_Redesign_Guard
  imports Coercion_Prototype_Test
begin

text \<open>The limit on created parameters (plan 7.4) and the first-use pass, on family 26 of 13.4: a
  nested pair of N typed components around a coercion, equal to an untyped variable.  The solver
  and a first-use pass each create N * N + 3 N parameters, while the limit grows with N.
  A pass counts the parameters it creates from zero, against the limit of the solver: where
  solver and pass together create more than the limit, but neither does alone, the text is read
  and no pass reaches the limit.  Where the solver alone reaches the limit: error E6, on a text
  that stock reads.\<close>

consts on_real_g :: "real \<Rightarrow> bool"

ML_val \<open>
let
  fun const c = Const (c, dummyT);
  fun term n =
    const \<^const_name>\<open>HOL.eq\<close> $ Free ("p", dummyT) $
      fold_rev (fn k => fn t =>
          const \<^const_name>\<open>Pair\<close> $ Free ("n" ^ string_of_int k, \<^typ>\<open>nat\<close>) $ t) (1 upto n)
        (const \<^const_name>\<open>on_real_g\<close> $ Free ("n0", \<^typ>\<open>nat\<close>));
  val keys =
    ["is the limit on created parameters", "parameters created",
     "parameters created by first-use passes",
     "points at which a first-use pass reached the limit on created parameters",
     "first-use passes", "first-use types taken"];
  fun lines ctxt n =
    let
      val t = term n;
      val new = Config.put Coercion_Inference.coercion_legacy false ctxt;
      fun outcome c =
        (case Exn.result (Syntax.check_term c) t of
          Exn.Res _ => "reads"
        | Exn.Exn exn => "ERROR " ^ hd (split_lines (Runtime.exn_message exn)));
      val counts =
        Coercion_Inference.infer_counts new [t] @ Coercion_Inference.infer_operation_counts new [t];
      fun count key =
        "  " ^ key ^ ": " ^
          (case AList.lookup (op =) counts key of SOME k => string_of_int k | NONE => "none");
    in
      ["N = " ^ string_of_int n,
       "  stock: " ^ outcome (Config.put Coercion_Inference.coercion_legacy true ctxt),
       "  new:   " ^ outcome new] @ map count keys
    end;
in
  Prototype_Readings.recorded_once (Prototype_Readings.first_use_only \<^context>)
    "readings_redesign_guard.txt" (fn ctxt => (maps (lines ctxt) [100, 150, 250, 300], []))
end
\<close>

end
