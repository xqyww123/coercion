(*  Title:      contrib/coercion/tests/Tests/prototype_readings.ML

Tests of the coercion inference (Tools/coercion_inference.ML), ported from the prototype.  Each
text is read under the original inference (coercion_legacy, "stock") and under the new engine
("new"); the readings are compared with a recorded file next to the theory, and properties P2, P4,
P5, P6 and P10 and T14 (d) of ai-artifacts/COERCION_PLAN.md are checked on the engine's reading.
A difference is an error.  A test named by its recorded file runs under each setting of the solver
(recorded), unless its reading is one that no setting reaches (recorded_once).

A text is an Input.source with its position, so that it is read as a text of a theory is: the
parser puts a position constraint around a constant written with mixfix syntax only where the
position of its delimiter is reported, which it is not for an ML string.
*)

signature PROTOTYPE_READINGS =
sig
  val record: bool Config.T
  val settings: (string * (Proof.context -> Proof.context)) list
  val show: Proof.context -> term -> string
  val show_terms: Proof.context -> term list -> string
  val reading_case: Proof.context -> ('a -> string) -> string * (Proof.context -> 'a) -> string
  val conclude: string list -> unit
  val recorded_once: Proof.context -> string ->
    (Proof.context -> string list * string list) -> unit
  val recorded: Proof.context -> string -> (Proof.context -> string list * string list) -> unit
  val check_lines: Proof.context -> string -> (Proof.context -> string list) -> unit
  val same_result: Proof.context -> term Exn.result * term Exn.result -> bool
  val mirror: term -> term
  val takeovers: (string * (Proof.context -> Proof.context)) list
  val check_properties: Proof.context -> string option -> Input.source list -> unit
  val property_failures: Proof.context -> Input.source list -> string list
  val readings: (Proof.context -> Proof.context) -> (Proof.context -> term -> string) ->
    Proof.context -> Input.source list -> string list
  val compare_all: Proof.context -> string -> Input.source list -> unit
  val compare_pattern_all: Proof.context -> string -> Input.source list -> unit
  val compare_batch: Proof.context -> string -> Input.source list -> unit
  val position_types: Proof.context -> string -> Input.source list -> unit
  val counts: Proof.context -> Input.source -> string
  val term_counts: Proof.context -> term list -> string
  val compare_counts: Proof.context -> string -> Input.source list -> unit
end;

structure Prototype_Readings: PROTOTYPE_READINGS =
struct

(*the readings are written to the files instead of compared with them*)
val record = Attrib.setup_config_bool \<^binding>\<open>coercion_prototype_record\<close> (K false);


(** the settings of the solver **)

(*the reference solver, and the variants of the prototype's mutation runs (mutants.py): the
  solver, the check mode, the bounds of "auto"*)
val settings =
 [("reference", "reference", "none", []),
  ("fast", "fast", "none", []),
  ("fast_check", "fast", "against_sweep", []),
  ("rounds_by_sweep", "fast", "rounds_by_sweep", []),
  ("auto", "auto", "none", []),
  ("auto_takes_over", "auto", "against_sweep",
    [(Coercion_Inference.small, 1000000), (Coercion_Inference.sweeps, 0),
     (Coercion_Inference.sweeps0, 24)])]
 |> map (fn (name, solver, check, bounds) =>
    (name,
      Config.put Coercion_Inference.solver solver #>
      Config.put Coercion_Inference.check_mode check #>
      fold (fn (bound, k) => Config.put bound k) bounds));

(*the print modes of a PIDE process (Isabelle_Process.init), where the records were made*)
fun pide_modes f x =
  Print_Mode.with_modes [Syntax_Trans.no_bracketsN, Syntax_Trans.no_type_bracketsN] f x;


(** readings as text **)

fun var_types t =
  let
    fun bvars (Abs (x, T, b)) = cons (x, T) #> bvars b
      | bvars (t $ u) = bvars t #> bvars u
      | bvars _ = I;
  in rev (Term.add_frees t []) @ rev (bvars t []) end;

(*without line breaks: a reading is one line, whatever the lengths of the names in it*)
fun string_of_term ctxt = Pretty.unformatted_string_of o Syntax.pretty_term ctxt;
fun string_of_typ ctxt = Pretty.unformatted_string_of o Syntax.pretty_typ ctxt;

(*the term, then the types of its free and bound variables*)
fun show ctxt t =
  string_of_term ctxt t ^ "   [" ^
    commas (map (fn (x, T) => x ^ " :: " ^ string_of_typ ctxt T) (var_types t)) ^ "]";

fun show_terms ctxt = space_implode "  ||  " o map (show ctxt);

fun string_of_result pr (Exn.Res x) = pr x
  | string_of_result _ (Exn.Exn (ERROR msg)) = "ERROR " ^ hd (split_lines msg)
  | string_of_result _ (Exn.Exn exn) = "EXCEPTION " ^ Runtime.exn_message exn;

fun engine new = Config.put Coercion_Inference.coercion_legacy (not new);

(*a case: its name, then what f gives under the original inference and under the engine*)
fun reading_case ctxt pr (name, f) =
  cat_lines
   [name,
    "  stock: " ^ string_of_result pr (Exn.result f (engine false ctxt)),
    "  new:   " ^ string_of_result pr (Exn.result f (engine true ctxt))];
fun pattern_mode ctxt = Proof_Context.set_mode Proof_Context.mode_pattern ctxt;

(*the solver "auto" with the sweeps of the reference solver on every batch, until they have read
  k constraints or parameters, or until they reach their fixpoint number k*)
fun auto_sweeps reads =
  Config.put Coercion_Inference.solver "auto" #> Config.put Coercion_Inference.small 1000000 #>
  Config.put Coercion_Inference.sweeps 0 #> Config.put Coercion_Inference.sweeps0 reads;

val takeovers =
  map (fn k => ("after " ^ string_of_int k ^ " reads", auto_sweeps k))
    [0, 6, 12, 24, 48, 96, 192, 384] @
  map (fn k =>
      ("at fixpoint " ^ string_of_int k,
        auto_sweeps 1000000000 #> Config.put Coercion_Inference.takeover k))
    (0 upto 5);

val text = Syntax.implode_input;
fun read ctxt src = Exn.result (fn () => Syntax.read_term ctxt (text src)) ();

(*every redex, structurally: the printer contracts redexes*)
fun redexes (Abs (_, T, b) $ u) = (T, u) :: redexes b @ redexes u
  | redexes (t $ u) = redexes t @ redexes u
  | redexes (Abs (_, _, b)) = redexes b
  | redexes _ = [];

fun show_pattern ctxt t =
  show ctxt t ^ "   redexes: " ^
    (case redexes t of
      [] => "none"
    | rs => commas (rs |> map (fn (T, u) =>
        "binder type " ^ string_of_typ ctxt T ^ ", argument " ^
          (if Term.is_open u then "an open term" else string_of_term ctxt u))));


(** the recorded file and the outcome of a test **)

fun file ctxt name =
  Path.append (Resources.master_directory (Proof_Context.theory_of ctxt)) (Path.basic name);

(*the first difference of the lines from the recorded file, as lines of an error*)
fun differences ctxt name lines =
  let
    (*under the text it belongs to: the last line that is not indented*)
    fun first text (e :: es) (a :: acts) =
          if e = a then first (if String.isPrefix " " e then text else e) es acts
          else [text, "  recorded: " ^ e, "  now:      " ^ a]
      | first text [] (a :: _) = [text, "  recorded: (the end)", "  now:      " ^ a]
      | first text (e :: _) [] = [text, "  recorded: " ^ e, "  now:      (the end)"]
      | first _ [] [] = [];
  in
    (case first "" (split_lines (File.read (file ctxt name))) (lines @ [""]) of
      [] => []
    | lines' => ("The readings differ from " ^ name ^ ", first at:") :: lines')
  end;

(*a test fails with these lines, or passes*)
fun conclude failures = if null failures then () else error (cat_lines failures);

(*one run of a test named by its recorded file: the body gives the lines for the file and the
  other failures.  The run that records writes the file first, when the readings are recorded*)
fun run_recorded records ctxt name body =
  let
    val (lines, failures) = pide_modes body ctxt;
    val lines' = split_lines (Protocol_Message.clean_output (cat_lines lines));
    val _ =
      if records andalso Config.get ctxt record
      then File.write (file ctxt name) (cat_lines lines' ^ "\n") else ();
  in conclude (differences ctxt name lines' @ failures) end;

(*in the context as it is: a test that sets its solver itself, or whose reading no setting
  reaches*)
val recorded_once = run_recorded true;

(*under each setting of the solver; recorded from the first one, the reference solver*)
fun recorded ctxt name body =
  settings |> map_index I |> List.app (fn (i, (setting, put)) =>
    run_recorded (i = 0) (put ctxt) name body
      handle ERROR msg => error ("Under the setting " ^ setting ^ ":\n" ^ msg));

fun check_lines ctxt name body = recorded ctxt name (fn ctxt' => (body ctxt', []));


(** properties of the engine's reading of one text **)

(*two readings that differ at most in the names of the type variables the context does not
  declare*)
fun same_reading ctxt (t, u) =
  let
    val thy = Proof_Context.theory_of ctxt;
    val generalize =
      (Term.map_types o Term.map_atyps)
        (fn T as TFree (a, S) =>
            if is_some (Variable.def_sort ctxt (a, ~1)) then T else TVar ((a, 0), S)
          | T => T);
    val (t', u') = apply2 generalize (t, u);
  in Pattern.matches thy (t', u') andalso Pattern.matches thy (u', t') end;

(*an error text without the types and terms it names*)
fun error_class msg =
  let
    fun drop_quoted (#"\"" :: cs) = drop_quoted (drop 1 (drop_prefix (fn c => c <> #"\"") cs))
      | drop_quoted (c :: cs) = c :: drop_quoted cs
      | drop_quoted [] = [];
  in String.implode (drop_quoted (String.explode (hd (split_lines msg)))) end;

fun same_result ctxt (Exn.Res t, Exn.Res u) = same_reading ctxt (t, u)
  | same_result _ (Exn.Exn (ERROR msg1), Exn.Exn (ERROR msg2)) =
      error_class msg1 = error_class msg2
  | same_result _ _ = false;

(*P4: the other order of the two sides of every conjunction, disjunction and equation, of the two
  branches of every conditional, and of the elements of every set literal (a list is a nested
  term: the order of its elements is not covered)*)
local

(*"not equal" is an abbreviation before the check*)
val swapped =
  [\<^const_name>\<open>HOL.conj\<close>, \<^const_name>\<open>HOL.disj\<close>, \<^const_name>\<open>HOL.eq\<close>,
   \<^const_abbrev>\<open>not_equal\<close>];

fun const_name t = (case Type.strip_constraints t of Const (c, _) => SOME c | _ => NONE);

(*the head with the constraint around it, its name, the arguments*)
fun dest_app t =
  (case Term.strip_comb t of
    (c as Const ("_type_constraint_", _), f :: (args as _ :: _)) => (c $ f, const_name f, args)
  | (f, args) => (f, const_name f, args));

(*a set literal: its elements, each with the head applied to it, and its end (the empty set is an
  abbreviation before the check)*)
fun dest_literal t =
  let
    val ends = [\<^const_abbrev>\<open>Set.empty\<close>, \<^const_name>\<open>bot\<close>];
    fun dest t =
      if exists (fn c => const_name t = SOME c) ends then SOME ([], t)
      else
        (case dest_app t of
          (f, SOME \<^const_name>\<open>insert\<close>, [a, l]) =>
            Option.map (apfst (fn elems => (f, a) :: elems)) (dest l)
        | _ => NONE);
  in dest t end;

in

fun mirror (Abs (x, T, b)) = Abs (x, T, mirror b)
  | mirror (t as _ $ _) =
      (case dest_literal t of
        SOME (elems, tail) =>
          fold_rev (fn (f, a) => fn l => f $ a $ l)
            (map #1 elems ~~ rev (map (mirror o #2) elems)) tail
      | NONE =>
          (case dest_app t of
            (f, SOME c, [a, b]) =>
              if member (op =) swapped c then f $ mirror b $ mirror a
              else f $ mirror a $ mirror b
          | (f, SOME \<^const_name>\<open>If\<close>, [c, a, b]) => f $ mirror c $ mirror b $ mirror a
          | (f, _, args) => Term.list_comb (mirror f, map mirror args)))
  | mirror t = t;

end;

(*the failed properties of one text*)
fun failed_properties ctxt extra src =
  let
    val s = Input.string_of src;
    val new = engine true ctxt;
    val reading = read new src;
    val guard = (case reading of Exn.Exn (ERROR msg) => String.isSubstring "unbounded depth" msg
      | _ => false);
    val pr = string_of_result (show ctxt);

    (*the two results, when they are not the same reading*)
    fun differ results =
      if same_result ctxt results then NONE else SOME [pr (#1 results), pr (#2 results)];

    (*P2: a text that plain type inference reads is read the same*)
    fun plain () =
      (case (read (Config.put Subtyping.coercion_enabled false ctxt) src, reading) of
        (plain as Exn.Res t0, Exn.Res t) => if t0 = t then NONE else SOME [pr plain, pr reading]
      | (plain as Exn.Res _, _) => SOME [pr plain, pr reading]
      | _ => NONE);

    (*P10: the check changes nothing on its own output*)
    fun stable () =
      (case reading of
        Exn.Res t =>
          let val t' = Syntax.check_term new t
          in if t' = t then NONE else SOME [pr reading, show ctxt t'] end
      | _ => NONE);

    (*P4*)
    fun order () =
      let
        val t = Syntax.parse_term new (text src);
        val check = Exn.result (Syntax.check_term new);
      in differ (Exn.map_res mirror (check t), check (mirror t)) end;

    (*P5: a term of the batch that shares nothing with the text does not change its reading*)
    fun batch () =
      (case extra of
        NONE => NONE
      | SOME s' =>
          differ (reading, Exn.result (fn () => hd (Syntax.read_terms new [text src, s'])) ()));

    (*P6: declaring the types chosen for the free variables does not change the reading*)
    fun declared () =
      (case reading of
        Exn.Res t =>
          let
            val frees =
              Term.add_frees t []
              |> filter (fn (x, _) => is_none (Proof_Context.def_type ctxt (x, ~1)));
            val new' = fold (Variable.declare_term o Free) frees new;
          in if null frees then NONE else differ (reading, read new' src) end
      | _ => NONE);

    (*T14 (d): the solver "auto" reads the text the same wherever its sweeps stop and the
      incremental solver takes over*)
    fun takes_over () =
      takeovers |> get_first (fn (_, auto) => differ (reading, read (auto new) src));

    fun failed (name, property) =
      (case Exn.result property () of
        Exn.Res NONE => NONE
      | Exn.Res (SOME results) =>
          SOME (cat_lines ((name ^ " fails for " ^ quote s ^ ":") :: map (prefix "  ") results))
      | Exn.Exn exn => SOME (name ^ " raises for " ^ quote s ^ ": " ^ Runtime.exn_message exn));
  in
    (*a text that ends in the count guard takes seconds in this version; only P2 is checked*)
    map_filter failed
      (("P2", plain) ::
        (if guard then []
         else
          [("P10", stable), ("P4", order), ("P5", batch), ("P6", declared),
           ("T14 (d)", takes_over)]))
  end;

fun check_properties ctxt extra texts =
  (case maps (failed_properties ctxt extra) texts of
    [] => ()
  | failures => error (cat_lines failures));

(*a term that shares nothing with a text and needs a coercion, where the context has one*)
fun unrelated ctxt =
  if can (Syntax.read_typ ctxt) "real" then SOME "inverse (2::nat) = (1::real)" else NONE;


(** the tests **)

(*the two readings of each text*)
fun readings mode pr ctxt texts =
  texts |> map (fn src =>
    reading_case ctxt (pr ctxt)
      (Input.string_of src, fn ctxt' => Syntax.read_term (mode ctxt') (text src)));

(*the failed properties of texts, with the unrelated term of the context for P5*)
fun property_failures ctxt = maps (failed_properties ctxt (unrelated ctxt));

(*default mode, with the properties*)
fun compare_all ctxt name texts =
  recorded ctxt name (fn ctxt => (readings I show ctxt texts, property_failures ctxt texts));

(*pattern mode*)
fun compare_pattern_all ctxt name texts =
  check_lines ctxt name (fn ctxt => readings pattern_mode show_pattern ctxt texts);

(*one batch*)
fun compare_batch ctxt name srcs = check_lines ctxt name (fn ctxt =>
  let
    fun rd new = Exn.result (fn () => Syntax.read_terms (engine new ctxt) (map text srcs)) ();
    val pr = string_of_result (show_terms ctxt);
  in
    [commas_quote (map Input.string_of srcs), "  stock: " ^ pr (rd false),
     "  new:   " ^ pr (rd true)]
  end);

(*the types at the positions of a text, computed as Syntax.check_terms computes them*)
fun position_types ctxt name srcs = check_lines ctxt name (fn ctxt =>
  let
    val new = engine true ctxt;
    fun types src =
      let
        val t = Syntax.parse_term new (text src);
        val (_, raw) = Proof_Context.prepare_sorts new [t];
        val (ts, ps) = Type_Infer_Context.prepare_positions new raw;
        val us = Coercion_Inference.infer new (ts @ map (Logic.mk_type o snd) ps);
      in
        cat_lines
         [Input.string_of src, "  new:       " ^ show new (hd us),
          "  positions: " ^
            commas (map (string_of_typ new o Logic.dest_type) (drop (length ts) us))]
      end;
  in map types srcs end);

(*the operation counts of the engine's solver on terms, on the batch that Syntax.check_terms makes
  of them; nothing when plain type inference reads them, or when the engine's error comes before
  its solver*)
fun term_counts ctxt ts0 =
  let
    val new = engine true ctxt;
    val (_, raw) = Proof_Context.prepare_sorts new ts0;
    val (ts, ps) = Type_Infer_Context.prepare_positions new raw;
  in
    commas (map (fn (name, n) => string_of_int n ^ " " ^ name)
      (Coercion_Inference.infer_counts new (ts @ map (Logic.mk_type o snd) ps)))
  end;

fun counts ctxt src = term_counts ctxt [Syntax.parse_term (engine true ctxt) (text src)];

fun compare_counts ctxt name srcs =
  check_lines ctxt name (fn ctxt =>
    maps (fn src => [Input.string_of src, "  " ^ counts ctxt src]) srcs);

end;
