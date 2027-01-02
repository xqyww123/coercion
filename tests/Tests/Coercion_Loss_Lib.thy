theory Coercion_Loss_Lib
  imports Coercion_Prototype_Test
begin

text \<open>The readers of the loss tests, in a theory with no coercion into \<open>fun\<close>, so that a test can
  use them in a context without one.\<close>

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

fun positional locale srcs =
  ([((locale, Position.none),
     (("", false), (Expression.Positional (map (Option.map text) srcs), [])))], []);

(*the assumptions of a locale instance*)
fun instance locale srcs ctxt =
  let val ((propss, _, _, _, _), _) = Expression.read_goal_expression (positional locale srcs) ctxt
  in flat propss end;

(*the instances of a locale's parameters in a declaration that imports the locale and ends with
  the elements elems, which Expression reads in one batch with the instances*)
fun declaration_instance locale srcs elems ctxt =
  let
    val ((_, deps, _, _), _) =
      Expression.read_declaration (positional locale srcs) I elems ctxt;
    val (name, phi) = hd deps;
  in
    map (fn ((x, T), _) => Morphism.term phi (Free (x, T)))
      (Locale.params_of (Proof_Context.theory_of ctxt) name)
  end;

(*a command on a local theory of the theory of ctxt, under the switch coercion_legacy of ctxt*)
fun on_theory f ctxt =
  Named_Target.theory_init (Proof_Context.theory_of ctxt)
  |> Config.put Coercion_Inference.coercion_legacy
    (Config.get ctxt Coercion_Inference.coercion_legacy)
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

end
