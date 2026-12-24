theory Coercion_Tools
  imports Coercion_Prototype_T11 Coercion_Cycle
begin

text \<open>The tools of section 12 of the plan (section 1 item 36): the message of
  \<open>coercion_trace\<close> on the batch of a text, by \<open>Coercion_Inference.trace_text\<close>, which the option
  prints as a tracing message; and the text of \<open>print_coercions\<close>, by
  \<open>Subtyping.pretty_coercions\<close>.  The texts are read as the checks after stage -200 see them
  (\<open>T11_Setup.batch\<close>), so that the stand-in kinds of T11 decide their nodes.\<close>

ML \<open>
structure Tools_Test =
struct

(*the message of coercion_trace on a batch, or why there is none*)
fun message_lines name message =
  name ::
    (case Exn.result message () of
      Exn.Res (SOME text) => map (prefix "  ") (split_lines text)
    | Exn.Res NONE => ["  no message"]
    | Exn.Exn (ERROR msg) => ["  ERROR " ^ hd (split_lines msg)]
    | Exn.Exn exn => Exn.reraise exn);

(*on each text, as the checks after stage -200 see it*)
fun trace_lines ctxt srcs =
  let val ctxt' = Config.put Coercion_Inference.coercion_legacy false ctxt in
    srcs |> maps (fn src =>
      message_lines (Input.string_of src) (fn () =>
        Coercion_Inference.trace_text ctxt' (T11_Setup.batch ctxt' src)))
  end;

(*on the batch of several texts, as Syntax.check_terms makes it*)
fun batch_trace_lines ctxt srcs =
  message_lines (commas_quote (map Input.string_of srcs)) (fn () =>
    Prototype_Readings.solver_counts Coercion_Inference.trace_text ctxt
      (map (Syntax.parse_term ctxt o Syntax.implode_input) srcs));

fun traces ctxt name srcs =
  Prototype_Readings.check_lines ctxt name (fn ctxt' => trace_lines ctxt' srcs);

fun print_lines ctxt =
  map (prefix "  ") (split_lines (Pretty.string_of (Subtyping.pretty_coercions ctxt)));

end
\<close>


section \<open>\<open>coercion_trace\<close>\<close>

text \<open>The texts are meant to give every kind of line: a first-use type kept (\<open>x\<close> in the first
  text), and one not kept (\<open>y\<close> in the second and third), then fixed by the uses, and then a
  round, C2 (\<open>real\<close> and \<open>int\<close> have \<open>int\<close> and \<open>nat\<close> below them); parts of a type that first use
  or a round chose (\<open>xs\<close>; the domain and the range of \<open>f\<close>, by C1 and C2); a bound variable with
  a binder context; a type fixed by the uses (\<open>z\<close>); variables that no use types (\<open>x\<close> and \<open>y\<close>).  A
  text that ordinary type inference reads has no message.  Coercions at a written type, as a map
  function, under a binder, and at the body of an abstraction under a constraint.  Nodes of the
  stand-in kinds decided by final rounds: one, and three (T11).  Last, a batch of two texts.\<close>

context
  fixes n :: nat and A :: "nat set" and r :: real and ns :: "nat list" and rs :: "real list"
    and Hg :: "'a grp list"
begin

ML_val \<open>
Prototype_Readings.check_lines \<^context> "readings_tools_trace.txt" (fn ctxt =>
 Tools_Test.trace_lines ctxt
 [\<open>sqrt x = 2 \<and> x \<le> card A\<close>,
  \<open>sqrt y = 2 \<and> y \<le> card A \<and> pint y\<close>,
  \<open>sqrt y = 2 \<and> pint y\<close>,
  \<open>sqrt (xs ! 1) = 2 \<and> xs ! 0 = n\<close>,
  \<open>sqrt (xs ! 1) = 2 \<and> pint (xs ! 0)\<close>,
  \<open>map f ns = rs \<and> sqrt n = 2\<close>,
  \<open>\<forall>x\<in>A. sqrt x = 2\<close>,
  \<open>z \<and> sqrt n = 2\<close>,
  \<open>x = y \<and> sqrt n = 2\<close>,
  \<open>n \<le> card A\<close>,
  \<open>(n :: real) - 1 = r\<close>,
  \<open>rs = ns\<close>,
  \<open>\<forall>k::nat. sqrt k \<le> r\<close>,
  \<open>on_real (((\<lambda>k. n) :: nat \<Rightarrow> real) 0)\<close>,
  \<open>filter (\<lambda>H. dot_parent H \<noteq> H) Hg\<close>,
  \<open>fkn x \<and> on_real wpickf\<close>] @
 Tools_Test.batch_trace_lines ctxt [\<open>sqrt x = 2\<close>, \<open>x \<le> card A\<close>])
\<close>

end


section \<open>\<open>print_coercions\<close>\<close>

text \<open>On \<open>Complex_Main\<close>, and on this theory: with the stand-ins below, a derived coercion (from
  \<open>ta\<close> to \<open>tc\<close>), and one that takes the declared coercion of a pair on its way (from \<open>ta\<close> to
  \<open>td\<close>: \<open>tb_td\<close>, not \<open>tb_tc\<close> and \<open>tc_td\<close>, as F3 takes it); a map function with an invariant
  argument and one fixed to \<open>nat\<close>, and a constant with each kind of coercion argument; derived
  coercions between types with arguments in the two shapes of 4.3 item 19 of the plan (from \<open>vc\<close>
  to \<open>va\<close>, from \<open>wc\<close> to \<open>wa\<close>), each step with type variables of its own, and one whose steps
  meet at types that do not unify, where only the map function of \<open>tf\<close> joins them (from \<open>xa\<close> to
  \<open>xb\<close>); with \<open>Coercion_Cycle\<close>, coercions on a cycle.\<close>

typedecl ta
typedecl tb
typedecl tc
typedecl td
typedecl ('a, 'b, 'c) tf
typedecl ('a, 'b) va
typedecl ('a, 'b) vb
typedecl ('a, 'b) vc
typedecl ('a, 'b) wa
typedecl ('a, 'b) wb
typedecl ('a, 'b) wc
typedecl 'a xa
typedecl 'a xb

consts
  ta_tb :: "ta \<Rightarrow> tb"
  tb_tc :: "tb \<Rightarrow> tc"
  tc_td :: "tc \<Rightarrow> td"
  tb_td :: "tb \<Rightarrow> td"
  map_tf :: "('a \<Rightarrow> 'b) \<Rightarrow> ('a, 'c, nat) tf \<Rightarrow> ('b, 'c, nat) tf"
  three_args :: "'a \<Rightarrow> 'b \<Rightarrow> 'c \<Rightarrow> bool"
  vb_va :: "('a, 'b) vb \<Rightarrow> (nat, 'b) va"
  vc_vb :: "('a, 'b) vc \<Rightarrow> ('a, nat) vb"
  wb_wa :: "('a, 'b) wb \<Rightarrow> ('a, 'b list) wa"
  wc_wb :: "('a, 'b) wc \<Rightarrow> ('a, 'b list) wb"
  xa_tf :: "'a xa \<Rightarrow> (nat, 'a, nat) tf"
  tf_xb :: "(int, 'a, nat) tf \<Rightarrow> 'a xb"

declare [[coercion ta_tb]] [[coercion tb_tc]] [[coercion tc_td]] [[coercion tb_td]]
  [[coercion_map map_tf]] [[coercion_args three_args + - 0]]
  [[coercion vb_va]] [[coercion vc_vb]] [[coercion wb_wa]] [[coercion wc_wb]]
  [[coercion xa_tf]] [[coercion tf_xb]]

ML_val \<open>
Prototype_Readings.recorded_once \<^context> "readings_tools_print.txt" (fn ctxt =>
  ("Complex_Main" :: Tools_Test.print_lines (Proof_Context.init_global \<^theory>\<open>Complex_Main\<close>) @
   "Coercion_Tools" :: Tools_Test.print_lines ctxt, []))
\<close>


section \<open>A round among the operators' types\<close>

text \<open>7.6 "when nothing else can move", item 2, on stand-ins of \<open>Coercion_Loss\<close>'s: \<open>tm_app\<close> for
  \<open>emeasure\<close>, a coercion into \<open>fun\<close>, declared last, since it changes the readings above, and
  \<open>tp_tm\<close> for \<open>measure_pmf\<close>: without a coercion into \<open>tm\<close>, F5 gives the type of \<open>M\<close> its head
  \<open>tm\<close> at the first fixpoint, and the round is not reached.  The round chooses the type of \<open>M\<close> in
  both texts with \<open>first_use\<close> off, and in the first with it on; with it on, C0 takes the type of
  the first use of \<open>M\<close> in the second, \<open>tm_sets M\<close>.\<close>

typedecl 'a tm
typedecl 'a tp

consts
  tm_app :: "'a tm \<Rightarrow> 'a set \<Rightarrow> real"
  tp_tm :: "'a tp \<Rightarrow> 'a tm"
  tm_sets :: "'a tm \<Rightarrow> 'a set set"

declare [[coercion tm_app]] [[coercion tp_tm]]

ML_val \<open>
Tools_Test.traces \<^context> "readings_tools_trace_operators.txt"
 [\<open>M B = 0 \<Longrightarrow> B \<in> tm_sets M\<close>,
  \<open>B \<in> tm_sets M \<Longrightarrow> M B = 0\<close>]
\<close>

end
