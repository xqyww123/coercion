theory Coercion_Loss
  imports Coercion_Prototype_Test2
begin

text \<open>The texts of the analysis of the census's \<open>loss\<close> records (13.3 item 2) and of the rulings on
  them (section 1 item 23).  Each group holds the texts that its fix is to change and the controls
  that it must not change.  A line gives the reading of the original inference (stock) and of the
  engine (new).\<close>

ML \<open>
structure Loss_Readings =
struct

val text = Syntax.implode_input;

(*a case read by a function of the context: its name, then the results of both inferences*)
fun both ctxt = Prototype_Readings.reading_case ctxt (Prototype_Readings.show_terms ctxt);

fun prop src ctxt = [Syntax.read_prop ctxt (text src)];

(*the counts of the engine's solver on terms as parsed (the batch Syntax.check_terms makes)*)
fun counts ctxt (name, parse) =
  cat_lines ["counts of " ^ name, "  " ^ Prototype_Readings.term_counts ctxt (parse ctxt)];

fun parsed src ctxt = [Syntax.parse_term ctxt (text src)];

(*the attributes "of" and "where", with the positions of their arguments*)
fun inst_of th srcs ctxt =
  [Thm.prop_of (Rule_Insts.of_rule ctxt (map (Option.map text) srcs, []) [] th)];

fun inst_where th insts ctxt =
  [Thm.prop_of
    (Rule_Insts.where_rule ctxt
      (map (fn (xi, src) => ((xi, Input.pos_of src), text src)) insts) [] th)];

(*the assumptions of a locale instance*)
fun instance locale srcs ctxt =
  let
    val expr =
      ([((locale, Position.none),
         (("", false), (Expression.Positional (map (Option.map text) srcs), [])))], []);
    val ((propss, _, _, _, _), _) = Expression.read_goal_expression expr ctxt;
  in flat propss end;

(*a command on a local theory of the theory of ctxt, under the switches of ctxt*)
fun on_theory f ctxt =
  Named_Target.theory_init (Proof_Context.theory_of ctxt)
  |> fold (fn switch => Config.put switch (Config.get ctxt switch))
    [Coercion_Inference.coercion_legacy, Coercion_Inference.first_use]
  |> f;

fun spec src = ((Binding.empty_atts, text src), [], []);

fun definition decl src =
  on_theory (fn lthy =>
    let
      val ((_, (_, th)), _) =
        Specification.definition_cmd {verbose = false} (SOME decl) [] []
          (Binding.empty_atts, text src) lthy;
    in [Thm.prop_of th] end);

(*the abbreviation's body: its constant exported from the local theory that has it*)
fun abbreviation decl src =
  on_theory (fn lthy =>
    let
      val lthy' =
        Specification.abbreviation_cmd {verbose = false} Syntax.mode_default (SOME decl) []
          (text src) lthy;
      val name = Binding.name_of (#1 decl);
    in [Assumption.export_term lthy' lthy (Syntax.read_term lthy' name)] end);

fun function decl srcs =
  on_theory (fn lthy =>
    let
      val ctxt' =
        Function_Fun.add_fun_cmd {verbose = false} [decl] (map spec srcs) Function_Fun.fun_config
          lthy;
    in map Thm.prop_of (Proof_Context.get_thms ctxt' (Binding.name_of (#1 decl) ^ ".simps")) end);

(*Inductive.add_inductive_cmd or Inductive_Set.add_inductive_cmd, with parameters (for)*)
fun inductive add decl params srcs =
  on_theory (fn lthy =>
    let val (res: Inductive.result, _) = add false false [decl] params (map spec srcs) [] lthy
    in map Thm.prop_of (#intrs res) end);

end
\<close>


section \<open>Instantiations: the type of a theorem variable is a coercion target\<close>

locale loss_lp =
  fixes z :: "'a::real_normed_vector"
  assumes "norm z \<ge> 0"

context
  fixes p :: nat and x :: int and c :: real and g :: "nat \<Rightarrow> nat" and A :: "nat set"
begin

ML_val \<open>
let
  val texts =
   [\<open>(p :: _::field) = c\<close>,
    \<open>\<forall>n::nat. sqrt n \<le> n - 1\<close>];
  val any_eq =
    Const (\<^const_name>\<open>HOL.eq\<close>, Type_Infer.anyT \<^sort>\<open>type\<close>) $
      Free ("p", \<^typ>\<open>nat\<close>) $ Free ("c", \<^typ>\<open>real\<close>);
in
Prototype_Readings.recorded \<^context> "readings_loss_instantiation.txt" (fn ctxt =>
 Prototype_Readings.with_properties ctxt texts
  (map (Loss_Readings.both ctxt)
   [("dvd_def[of p x]", Loss_Readings.inst_of @{thm dvd_def} [SOME \<open>p\<close>, SOME \<open>x\<close>]),
    ("add.assoc[of p \"x * x\"]",
      Loss_Readings.inst_of @{thm add.assoc} [SOME \<open>p\<close>, SOME \<open>x * x\<close>]),
    ("divide_self[of p]", Loss_Readings.inst_of @{thm divide_self} [SOME \<open>p\<close>]),
    ("LIMSEQ_iff[of \"\<lambda>n. n\"]", Loss_Readings.inst_of @{thm LIMSEQ_iff} [SOME \<open>\<lambda>n. n\<close>]),
    ("sum_mono[of A \"\<lambda>i. c / 2\" \"\<lambda>i. g i\"]",
      Loss_Readings.inst_of @{thm sum_mono} [SOME \<open>A\<close>, SOME \<open>\<lambda>i. c / 2\<close>, SOME \<open>\<lambda>i. g i\<close>]),
    ("ext[of \"\<lambda>n. g n\" \"\<lambda>_. c\"]",
      Loss_Readings.inst_of @{thm ext} [SOME \<open>\<lambda>n. g n\<close>, SOME \<open>\<lambda>_. c\<close>]),
    ("dvd_def[where b = p and a = x]",
      Loss_Readings.inst_where @{thm dvd_def} [(("b", 0), \<open>p\<close>), (("a", 0), \<open>x\<close>)]),
    ("dvd_def[of y x], y undeclared", Loss_Readings.inst_of @{thm dvd_def} [SOME \<open>y\<close>, SOME \<open>x\<close>]),
    ("loss_lp p", Loss_Readings.instance "loss_lp" [SOME \<open>p\<close>]),
    ("control: zdvd_antisym_nonneg[of x p]",
      Loss_Readings.inst_of @{thm zdvd_antisym_nonneg} [SOME \<open>x\<close>, SOME \<open>p\<close>]),
    ("add.commute[of p x]", Loss_Readings.inst_of @{thm add.commute} [SOME \<open>p\<close>, SOME \<open>x\<close>]),
    ("add.commute[of x p]", Loss_Readings.inst_of @{thm add.commute} [SOME \<open>x\<close>, SOME \<open>p\<close>]),
    ("ML batch [TYPE(?'a), C[?'a] p, C[?'a] c]", fn ctxt =>
      let val P = TVar (("?'a", 0), \<^sort>\<open>type\<close>) in
        Syntax.check_terms ctxt
         [Logic.mk_type P, Type.constraint P (Free ("p", \<^typ>\<open>nat\<close>)),
          Type.constraint P (Free ("c", \<^typ>\<open>real\<close>))]
      end),
    ("control: ML term Const (HOL.eq, anyT) $ p $ c", fn ctxt =>
      [Syntax.check_term ctxt any_eq])] @
   Prototype_Readings.readings I Prototype_Readings.show ctxt texts @
   map (Loss_Readings.counts ctxt)
    [("control: ML term Const (HOL.eq, anyT) $ p $ c", K [any_eq])] @
   map (fn src => Loss_Readings.counts ctxt (Input.string_of src, Loss_Readings.parsed src))
    texts))
end
\<close>

end


section \<open>Waiting operators: the type of an operator from its own bounds\<close>

typedecl 'a pm
typedecl 'a ms2
typedecl ('i, 'a) fm

consts
  pm2m :: "'a pm \<Rightarrow> 'a msr"
  mrel :: "'a msr \<Rightarrow> 'a set \<Rightarrow> bool"
  msp :: "'a msr \<Rightarrow> 'a set"
  em2 :: "'a ms2 \<Rightarrow> 'a set \<Rightarrow> real"
  mrel2 :: "'a ms2 \<Rightarrow> 'a set \<Rightarrow> bool"
  Pf2 :: "('a \<Rightarrow> 'a ms2) \<Rightarrow> 'a \<Rightarrow> bool"
  fproj :: "('i, 'a) fm \<Rightarrow> 'i \<Rightarrow> 'a"
  fdom :: "('i, 'a) fm \<Rightarrow> 'i set"
  msets :: "'a msr \<Rightarrow> 'a set set"
  Pi2 :: "'i set \<Rightarrow> ('i \<Rightarrow> 'a set) \<Rightarrow> ('i, 'a) fm set"
  PiF2 :: "'i set set \<Rightarrow> ('i \<Rightarrow> 'a msr) \<Rightarrow> ('i, 'a) fm msr"
  meas :: "'a msr \<Rightarrow> 'b msr \<Rightarrow> ('a \<Rightarrow> 'b) set"

declare [[coercion pm2m]] [[coercion em2]] [[coercion fproj]]

context
  fixes Hs :: "('b msr \<Rightarrow> bool) set" and Ms :: "'b msr set"
begin

text \<open>The last text, an operator bound by \<open>\<lambda>f\<close> and applied to \<open>g\<close>, ends in an error by design
  with the switch first_use off (P7, the operator line): no step can choose the type of \<open>f\<close>, below
  which the type of \<open>g\<close> lies, so the waiting operators all become functions, while F5 has made the
  type of the first \<open>f x\<close> an \<open>fm\<close>.  With the switch on, C0 gives \<open>g\<close> the type of its first use,
  and the text reads as the original reads it.  Its counts tell the round among the operators'
  types apart from the default.  The batch
  after the texts is the statement of \<open>measurable_PiF\<close> (\<open>HOL-Probability.Fin_Map\<close>, record L067)
  with stand-ins.\<close>

ML_val \<open>
let
  val texts =
      [\<open>mrel M A \<and> M A = 0\<close>,
       \<open>{N. N (msp N) \<le> 1}\<close>,
       \<open>mrel2 M A \<and> M A = 0\<close>,
       \<open>Pf2 f x \<and> f x A = 0\<close>,
       \<open>\<forall>M\<in>Ms. mrel M A \<longrightarrow> M A = 0\<close>,
       \<open>h \<in> Hs \<and> h M \<and> M A = 0\<close>,
       \<open>(\<lambda>f. x \<in> msp N \<longrightarrow> fdom (f x) = I \<and> (f x) i \<in> S) g \<and> g \<in> meas N K\<close>];
in
Prototype_Readings.recorded \<^context> "readings_loss_waiting.txt" (fn ctxt =>
 Prototype_Readings.with_properties ctxt texts
  (Prototype_Readings.readings I Prototype_Readings.show ctxt texts @
   map (Loss_Readings.both ctxt)
     [("the statement of measurable_PiF", fn ctxt =>
        Syntax.read_props ctxt (map Loss_Readings.text
         [\<open>\<And>x. x \<in> msp N \<Longrightarrow> fdom (f x) \<in> I \<and> (\<forall>i\<in>fdom (f x). (f x) i \<in> msp (M i))\<close>,
          \<open>\<And>J S. J \<in> I \<Longrightarrow> (\<And>i. i \<in> J \<Longrightarrow> S i \<in> msets (M i)) \<Longrightarrow>
            f -` (Pi2 J S) \<inter> msp N \<in> msets N\<close>,
          \<open>f \<in> meas N (PiF2 I M)\<close>]))] @
   [Loss_Readings.counts ctxt
     (Input.string_of (List.last texts), Loss_Readings.parsed (List.last texts))]))
end
\<close>

text \<open>T16 (13.5), with the switch \<open>Coercion_Inference.first_use\<close> on only: the plan's example
  of 7.6 "when nothing else can move", step 2, \<open>A \<in> sets M \<Longrightarrow> M A = 0\<close> (\<open>msets\<close> for \<open>sets\<close>;
  \<open>em\<close> and \<open>pm2m\<close> stand for the coercions \<open>emeasure\<close> and \<open>measure_pmf\<close>), and its other order.
  As written, C0 takes the first-use type of \<open>M\<close>, an \<open>msr\<close>, and step 2 is not reached.  In the
  other order the first use of \<open>M\<close> is as an operator, C0 does not take that function type, and
  the round of step 2 among the operators' types makes \<open>M\<close> an \<open>msr\<close>: \<open>em M A\<close> (MLML
  \<^verbatim>\<open>stage3/first_use_review/DECISION.md\<close> 2.6).  The second record says for each text
  whether the solver reached step 2, by the count of rounds among the operators' types.\<close>

ML_val \<open>
let
  val texts = [\<open>A \<in> msets M \<Longrightarrow> M A = 0\<close>, \<open>M A = 0 \<Longrightarrow> A \<in> msets M\<close>];
  val first_use = Prototype_Readings.first_use_only \<^context>;
  fun step_2 ctxt src =
    let
      val counts =
        Prototype_Readings.solver_counts Coercion_Inference.infer_counts ctxt
          [Syntax.parse_term ctxt (Loss_Readings.text src)];
    in
      (case AList.lookup (op =) counts "rounds among the operators' types" of
        SOME k => k > 0
      | NONE => false)
    end;
  fun reached b = "step 2 " ^ (if b then "reached" else "not reached");
in
  Prototype_Readings.compare_all first_use "readings_t16_waiting.txt" texts;
  Prototype_Readings.recorded_once first_use "readings_t16_waiting_step2.txt" (fn ctxt =>
    let
      val results =
        (texts ~~ [false, true]) |> map (fn (src, expected) =>
          let val (s, b) = (Input.string_of src, step_2 ctxt src) in
            (s ^ ": " ^ reached b,
             if b = expected then []
             else [s ^ ": " ^ reached b ^ ", predicted " ^ reached expected])
          end);
    in (map #1 results, maps #2 results) end)
end
\<close>

end


section \<open>Parameters inside headed bounds\<close>

typedecl 'a box
typedecl tg
typedecl 'a cell
typedecl 'a row

consts
  unbox :: "'a box \<Rightarrow> 'a"
  tg2box :: "tg \<Rightarrow> complex box"
  box2list :: "'a box \<Rightarrow> 'a list"
  csmult :: "'a::times \<Rightarrow> 'a cell \<Rightarrow> 'a cell"
  unit_cell :: "'a::one cell"
  pick2 :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"
  bmul :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"
  sbox :: "'a set \<Rightarrow> 'a box"
  row_of :: "'a cell \<Rightarrow> 'a row"
  Cc :: "complex cell"

declare [[coercion tg2box]] [[coercion box2list]] [[coercion row_of]]

context
  fixes r :: real and b :: "complex box" and zs :: "complex list" and bi :: "int box" and n :: nat
begin

text \<open>The last two texts end in errors: the documented limit of F8 (P7), a bound on one side
  only and a nested application.\<close>

ML_val \<open>
Prototype_Readings.compare_all \<^context> "readings_loss_headed.txt"
 [\<open>r = unbox (id b)\<close>,
  \<open>r = unbox (id (id b))\<close>,
  \<open>r = hd (id zs)\<close>,
  \<open>pick2 (csmult (4::nat) unit_cell) (id Cc)\<close>,
  \<open>bi = sbox {n}\<close>,
  \<open>r = unbox (bmul (bmul b b) (bmul b b))\<close>]
\<close>

end


section \<open>Arguments on the left-hand side of a defining equation\<close>

consts n00 :: nat

ML_val \<open>
Prototype_Readings.recorded_once \<^context> "readings_loss_definitions.txt" (fn ctxt =>
  (map (Loss_Readings.both ctxt)
   [("definition loss_f :: real \<Rightarrow> real where loss_f x = x + n00",
      Loss_Readings.definition (\<^binding>\<open>loss_f\<close>, SOME "real \<Rightarrow> real", NoSyn)
        \<open>loss_f x = x + n00\<close>),
    ("definition loss_g :: int \<times> int \<Rightarrow> int where \
      \loss_g = (\<lambda>(a, b). if a mod int n00 = 0 \<and> b mod int n00 = 0 then 0 \
      \else a mod n00 + b mod n00)",
      Loss_Readings.definition (\<^binding>\<open>loss_g\<close>, SOME "int \<times> int \<Rightarrow> int", NoSyn)
        \<open>loss_g =
          (\<lambda>(a, b). if a mod int n00 = 0 \<and> b mod int n00 = 0 then 0 else a mod n00 + b mod n00)\<close>),
    ("definition loss_c :: real \<Rightarrow> real where 0 < n00 \<Longrightarrow> loss_c x = x + n00",
      Loss_Readings.definition (\<^binding>\<open>loss_c\<close>, SOME "real \<Rightarrow> real", NoSyn)
        \<open>0 < n00 \<Longrightarrow> loss_c x = x + n00\<close>),
    ("definition loss_u (no type) where loss_u x = x + n00 + (1::real)",
      Loss_Readings.definition (\<^binding>\<open>loss_u\<close>, NONE, NoSyn)
        \<open>loss_u x = x + n00 + (1::real)\<close>),
    ("abbreviation loss_a :: real \<Rightarrow> real where loss_a x \<equiv> x + n00",
      Loss_Readings.abbreviation (\<^binding>\<open>loss_a\<close>, SOME "real \<Rightarrow> real", NoSyn)
        \<open>loss_a x \<equiv> x + n00\<close>),
    ("fun loss_m :: int \<times> int \<Rightarrow> int where loss_m (a, b) = a + b * n00",
      Loss_Readings.function (\<^binding>\<open>loss_m\<close>, SOME "int \<times> int \<Rightarrow> int", NoSyn)
        [\<open>loss_m (a, b) = a + b * n00\<close>]),
    ("fun loss_r :: real \<Rightarrow> nat \<Rightarrow> real, a recursive call with a coercion on an argument",
      Loss_Readings.function (\<^binding>\<open>loss_r\<close>, SOME "real \<Rightarrow> nat \<Rightarrow> real", NoSyn)
        [\<open>loss_r x 0 = x\<close>, \<open>loss_r x (Suc k) = loss_r k k\<close>]),
    ("control: inductive loss_ev :: real \<Rightarrow> bool where loss_ev (k::nat)",
      Loss_Readings.inductive Inductive.add_inductive_cmd
        (\<^binding>\<open>loss_ev\<close>, SOME "real \<Rightarrow> bool", NoSyn) [] [\<open>loss_ev (k::nat)\<close>]),
    ("definition loss_w :: real \<Rightarrow> real where \<And>x. loss_w x = x + n00",
      Loss_Readings.definition (\<^binding>\<open>loss_w\<close>, SOME "real \<Rightarrow> real", NoSyn)
        \<open>\<And>x. loss_w x = x + n00\<close>),
    ("control: inductive_set loss_it for f, the shape of iterates",
      Loss_Readings.inductive Inductive_Set.add_inductive_cmd
        (\<^binding>\<open>loss_it\<close>, SOME "('a \<Rightarrow> 'a) \<Rightarrow> 'a set", NoSyn)
        [(\<^binding>\<open>f\<close>, SOME "'a \<Rightarrow> 'a", NoSyn)]
        [\<open>x \<in> loss_it f \<Longrightarrow> f x \<in> loss_it f\<close>]),
    ("control: inductive_set loss_s for f where f n00 \<in> loss_s f",
      Loss_Readings.inductive Inductive_Set.add_inductive_cmd
        (\<^binding>\<open>loss_s\<close>, SOME "(real \<Rightarrow> real) \<Rightarrow> real set", NoSyn)
        [(\<^binding>\<open>f\<close>, SOME "real \<Rightarrow> real", NoSyn)] [\<open>f n00 \<in> loss_s f\<close>]),
    ("control: inductive loss_p for f where loss_p f (f n00)",
      Loss_Readings.inductive Inductive.add_inductive_cmd
        (\<^binding>\<open>loss_p\<close>, SOME "(real \<Rightarrow> real) \<Rightarrow> real \<Rightarrow> bool", NoSyn)
        [(\<^binding>\<open>f\<close>, SOME "real \<Rightarrow> real", NoSyn)] [\<open>loss_p f (f n00)\<close>])],
   []))
\<close>

context
  fixes f :: "real \<Rightarrow> real"
begin

ML_val \<open>
Prototype_Readings.check_lines \<^context> "readings_loss_statement.txt" (fn ctxt =>
  [Loss_Readings.both ctxt
    ("control: lemma fixes f :: real \<Rightarrow> real shows f x = x + n00",
      Loss_Readings.prop \<open>f x = x + n00\<close>)])
\<close>

end


section \<open>A variable fixed without a type is not declared\<close>

text \<open>\<open>n\<close> fixed as \<open>lemma fixes n shows \<dots>\<close> fixes it, before its statement is read (a
  \<open>context\<close> gives it a type at once).\<close>

ML_val \<open>
Prototype_Readings.compare_all
  (#2 (Proof_Context.add_fixes [(\<^binding>\<open>n\<close>, NONE, NoSyn)] \<^context>))
  "readings_loss_untyped_fix.txt" [\<open>n < length xs \<and> (n::real) / 2 < 1\<close>]
\<close>

ML_val \<open>
Prototype_Readings.compare_all \<^context> "readings_loss_undeclared.txt"
 [\<open>n < length xs \<and> (n::real) / 2 < 1\<close>]
\<close>

end
