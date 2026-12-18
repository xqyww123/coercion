theory Coercion_Prototype_R4_Precheck
  imports Coercion_Prototype_Test
begin

typedecl point
typedecl 'a C
consts
  pt :: "point \<Rightarrow> point set"
  gp :: "point \<Rightarrow> bool"
  cl :: "'a C \<Rightarrow> 'a C list"
  fC :: "nat C \<Rightarrow> bool"
  cg :: "'a \<Rightarrow> ('a \<Rightarrow> bool) \<Rightarrow> bool"
  gq :: "point set \<Rightarrow> bool"
declare [[coercion pt]]
declare [[coercion cl]]

text \<open>The last three texts: a parameter that gets a head without arguments from its bounds relates
  them again (MLML \<^verbatim>\<open>stage3/redesign/DECISION_MECHANISM.md\<close> 2.3 step 2), which reaches \<open>y\<close>
  inside \<open>(\<in>) y\<close>.  Expected with first use on: \<open>y :: point\<close> in all three, and \<open>gq (pt y)\<close> in
  the last two.\<close>

ML_val \<open>
Prototype_Readings.compare_all \<^context> "readings_r4_precheck.txt"
 [\<open>x1 = {x1} \<and> gp x1\<close>, \<open>gp x1 \<and> x1 = {x1}\<close>,
  \<open>x2 = [x2] \<and> fC x2\<close>, \<open>fC x2 \<and> x2 = [x2]\<close>,
  \<open>cg (p::point) ((\<in>) y)\<close>, \<open>cg (p::point) ((\<in>) y) \<and> gq y\<close>,
  \<open>cg (p::point) (\<lambda>S. y \<in> S) \<and> gq y\<close>]
\<close>

text \<open>The counts of the first-use pass on texts of this kind, each side of an equation first.  On
  each of them the closing of an application repeats, relating a parameter again and again to a
  type built on itself, until the pass reaches the limit on created parameters
  (MLML \<^verbatim>\<open>stage3/redesign/mechanism/IMPL_REPORT.md\<close> 2.2 and 7).\<close>

ML_val \<open>
let
  val keys =
    ["parameters created by first-use passes",
     "points at which a first-use pass reached the limit on created parameters",
     "first-use types taken"];
  fun lines ctxt src =
    let
      val counts =
        Prototype_Readings.solver_counts Coercion_Inference.infer_operation_counts ctxt
          [Syntax.parse_term ctxt (Syntax.implode_input src)];
      fun count key =
        "  " ^ key ^ ": " ^
          (case AList.lookup (op =) counts key of SOME k => string_of_int k | NONE => "none");
    in Input.string_of src :: map count keys end;
in
  Prototype_Readings.recorded_once (Prototype_Readings.first_use_only \<^context>)
    "readings_r4_precheck_counts.txt"
    (fn ctxt =>
      (maps (lines ctxt)
        [\<open>{x1} = x1 \<and> gp x1\<close>, \<open>x1 = {x1} \<and> gp x1\<close>,
         \<open>[x2] = x2 \<and> fC x2\<close>, \<open>x2 = [x2] \<and> fC x2\<close>], []))
end
\<close>

end
