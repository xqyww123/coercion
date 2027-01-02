(*  Title:      contrib/coercion/tests/Tests/prototype_readings.ML

Tests of the coercion inference (Tools/coercion_inference.ML), ported from the prototype.  Each
text is read under the original inference (coercion_legacy, "stock") and under the new engine
("new"); the readings are compared with a recorded file next to the theory, and properties P2, P4,
P5, P6 and P10 and T14 (d) of ai-artifacts/COERCION_PLAN.md are checked on the engine's reading.
A difference is an error.  A test named by its recorded file runs under each setting of the solver
(recorded), unless its reading is one that no setting reaches (recorded_once).  P4 compares the
reading with that in each order of the operands (13.5 T3) in which C0 took no first-use type,
where it took none as written either; where it took one as written or with all operands swapped,
the reading with all of them swapped is recorded.

A text is an Input.source with its position, so that it is read as a text of a theory is: the
parser puts a position constraint around a constant written with mixfix syntax only where the
position of its delimiter is reported, which it is not for an ML string.
*)

signature PROTOTYPE_READINGS =
sig
  val record: bool Config.T
  val string_of_term: Proof.context -> term -> string
  val string_of_typ: Proof.context -> typ -> string
  val string_of_result: ('a -> string) -> 'a Exn.result -> string
  val settings: (string * (Proof.context -> Proof.context)) list
  val show: Proof.context -> term -> string
  val show_terms: Proof.context -> term list -> string
  val reading_case: Proof.context -> ('a -> string) -> string * (Proof.context -> 'a) -> string
  val check_first_use: Proof.context -> term -> term Exn.result * int * int
  val conclude: string list -> unit
  val recorded_once: Proof.context -> string ->
    (Proof.context -> string list * string list) -> unit
  val recorded: Proof.context -> string -> (Proof.context -> string list * string list) -> unit
  val check_lines: Proof.context -> string -> (Proof.context -> string list) -> unit
  val same_result: Proof.context -> term Exn.result * term Exn.result -> bool
  val mirror: term -> term
  val mirror_at: (int -> bool) -> term -> term * int
  val same_types_in_all_orders: Proof.context -> string -> Input.source list -> unit
  val auto_sweeps: int -> Proof.context -> Proof.context
  val takeovers: (string * (Proof.context -> Proof.context)) list
  val with_properties: Proof.context -> Input.source list -> string list ->
    string list * string list
  val readings: (Proof.context -> Proof.context) -> (Proof.context -> term -> string) ->
    Proof.context -> Input.source list -> string list
  val compare_all: Proof.context -> string -> Input.source list -> unit
  val compare_errors: Proof.context -> string -> Input.source list -> unit
  val compare_pattern_all: Proof.context -> string -> Input.source list -> unit
  val compare_batch: Proof.context -> string -> Input.source list -> unit
  val position_types: Proof.context -> string -> Input.source list -> unit
  val counts: Proof.context -> Input.source -> string
  val solver_counts: (Proof.context -> term list -> 'a) -> Proof.context -> term list -> 'a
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


(** the first-use types that C0 took **)

(*the batch that the check at -100 is given, noted by a check just before it; only the first one:
  a check inside the inference (a learning run) notes nothing*)
structure Noted_Batch =
  Proof_Data (type T = term list option Unsynchronized.ref option; fun init _ = NONE);

val _ =
  Theory.setup (Context.theory_map
    (Syntax_Phases.term_check' ~101 "prototype_noted_batch" (fn ts => fn ctxt =>
      ((case Noted_Batch.get ctxt of
          SOME noted => if is_none (! noted) then noted := SOME ts else ()
        | NONE => ());
       NONE))));

(*the engine's reading of a parsed term, the first-use types that C0 took in it, and the
  parameters that give no type and have a head after a first-use pass: none when the solver does
  not run, or when the inference fails otherwise than by a clash*)
fun check_first_use ctxt t =
  let
    val new = engine true ctxt;
    val noted = Unsynchronized.ref NONE;
    val reading = Exn.result (Syntax.check_term (Noted_Batch.put (SOME noted) new)) t;
    val counts =
      (case ! noted of
        SOME ts =>
          (case Exn.result (Coercion_Inference.infer_operation_counts new) ts of
            Exn.Res counts => counts
          | Exn.Exn _ => [])
      | NONE => []);
    fun get key = the_default 0 (AList.lookup (op =) counts key);
  in
    (reading, get "first-use types taken",
      get "parameters marked as giving no type that have a head after a first-use pass")
  end;

(*the solver "auto" with the sweeps of the reference solver on every batch, until they have read
  k constraints or parameters, or C0 at a fixpoint would read past k, or until they reach their
  fixpoint number k*)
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

(*the first difference of the lines from the recorded file, as lines of an error, followed by the
  first 200 lines now (for a failure seen only in a build log)*)
fun differences ctxt name lines =
  let
    (*under the text it belongs to: the last line that is not indented*)
    fun first text (e :: es) (a :: acts) =
          if e = a then first (if String.isPrefix " " e then text else e) es acts
          else [text, "  recorded: " ^ e, "  now:      " ^ a]
      | first text [] (a :: _) = [text, "  recorded: (the end)", "  now:      " ^ a]
      | first text (e :: _) [] = [text, "  recorded: " ^ e, "  now:      (the end)"]
      | first _ [] [] = [];
    val path = file ctxt name;
  in
    if not (File.exists path) then ["No recorded file " ^ name]
    else
      (case first "" (split_lines (File.read path)) (lines @ [""]) of
        [] => []
      | lines' =>
          ("The readings differ from " ^ name ^ ", first at:") :: lines' @
            ("The first lines now:" :: map (prefix "  ") (take 200 lines)))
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
fun recorded_once ctxt name body = run_recorded true ctxt name body;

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

(*the term in the other order at the places that sel selects, by their numbers in pre-order, and
  the number of places; a set literal with fewer than two elements is no place*)
fun mirror_at sel t0 =
  let
    fun mir (Abs (x, T, b)) i = mir b i |>> (fn b' => Abs (x, T, b'))
      | mir (t as _ $ _) i =
          (case dest_literal t of
            SOME (elems as _ :: _ :: _, tail) =>
              let val (args, i') = fold_map mir (map #2 elems) (i + 1) in
                (fold_rev (fn (f, a) => fn l => f $ a $ l)
                  (map #1 elems ~~ (if sel i then rev args else args)) tail, i')
              end
          | _ =>
              (case dest_app t of
                (f, SOME c, [a, b]) =>
                  let
                    val place = member (op =) swapped c;
                    val (a', i1) = mir a (if place then i + 1 else i);
                    val (b', i2) = mir b i1;
                  in (if place andalso sel i then f $ b' $ a' else f $ a' $ b', i2) end
              | (f, SOME \<^const_name>\<open>If\<close>, [c, a, b]) =>
                  let
                    val (c', i1) = mir c (i + 1);
                    val (a', i2) = mir a i1;
                    val (b', i3) = mir b i2;
                  in (if sel i then f $ c' $ b' $ a' else f $ c' $ a' $ b', i3) end
              | (f, _, args) =>
                  let
                    val (f', i1) = mir f i;
                    val (args', i2) = fold_map mir args i1;
                  in (Term.list_comb (f', args'), i2) end))
      | mir t i = (t, i);
  in mir t0 0 end;

val mirror = #1 o mirror_at (K true);

(*the selections of n places for P4: all where n is at most 4, else each single place and each
  place left out*)
fun selections n =
  let val places = 0 upto n - 1 in
    if n <= 4 then
      map (fn bits => fn i => member (op =) bits i)
        (fold (fn i => fn bitss => bitss @ map (cons i) bitss) places [[]])
    else maps (fn i => [fn j => j = i, fn j => j <> i]) places
  end;

(*the constants whose two operands have one type; union and inter are abbreviations before the
  check*)
val operands_alike =
  [\<^const_name>\<open>HOL.eq\<close>, \<^const_abbrev>\<open>Set.union\<close>, \<^const_abbrev>\<open>Set.inter\<close>,
   \<^const_name>\<open>plus\<close>, \<^const_name>\<open>times\<close>];

fun perms [] = [[]]
  | perms xs =
      maps (fn i => map (cons (nth xs i)) (perms (nth_drop i xs))) (0 upto length xs - 1);

(*the term with the operands of these constants, the branches of every conditional and the
  elements of every set literal in every order*)
fun orders t =
  let fun all args = fold_rev (map_product cons o orders) args [[]] in
    (case dest_literal t of
      SOME (elems, tail) =>
        all (map #2 elems) |> maps perms
        |> map (fn args => fold_rev (fn (f, a) => fn l => f $ a $ l) (map #1 elems ~~ args) tail)
    | NONE =>
        (case dest_app t of
          (f, SOME \<^const_name>\<open>If\<close>, [c, a, b]) =>
            all [a, b] |> maps perms |> map (fn ab => Term.list_comb (f, c :: ab))
        | (f, SOME c, args as [_, _]) =>
            all args |> maps (if member (op =) operands_alike c then perms else single)
            |> map (fn args' => Term.list_comb (f, args'))
        | (f, _, args) => map (fn args' => Term.list_comb (f, args')) (all args)))
  end;

end;

(*1.1, operand order: each text gives its free variables the same types in all its orders*)
fun same_types_in_all_orders ctxt name srcs = recorded ctxt name (fn ctxt =>
  let
    val new = engine true ctxt;
    fun types t =
      string_of_result (fn u =>
          commas (map (fn (x, T) => x ^ " :: " ^ string_of_typ ctxt T)
            (sort_by #1 (Term.add_frees u []))))
        (Exn.result (Syntax.check_term new) t);
    fun check src =
      let
        val s = Input.string_of src;
        val all = distinct (op =) (map types (orders (Syntax.parse_term new (text src))));
      in
        (s ^ ": " ^ hd all,
          if length all = 1 then []
          else
            [cat_lines (("the types depend on the order of the operands in " ^ quote s ^ ":") ::
              map (prefix "  ") all)])
      end;
    val results = map check srcs;
  in (map #1 results, maps #2 results) end);

(*the properties of one text: the lines it adds to the record, and its failures*)
fun text_properties ctxt extra src =
  let
    val s = Input.string_of src;
    val new = engine true ctxt;
    val reading = read new src;
    val guard = (case reading of Exn.Exn (ERROR msg) => String.isSubstring "nest too deeply" msg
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

    (*P4: the readings in both orders, the first mirrored, the first-use types C0 took in each,
      and the parameters that give no type and have a head after a pass, in both; and the other
      orders, where C0 took no first-use type as written, each with the reading as written in that
      order and the readings in it*)
    val orders =
      if guard then NONE
      else
        SOME (Exn.result (fn () =>
          let
            val t = Syntax.parse_term new (text src);
            val (r, k, m) = check_first_use ctxt t;
            val t_mirrored = mirror t;
            val (r', k', m') = check_first_use ctxt t_mirrored;
            val others =
              if k <> 0 then []
              else
                selections (#2 (mirror_at (K false) t))
                |> map_filter (fn sel =>
                  let val t' = #1 (mirror_at sel t)
                  in if t' aconv t orelse t' aconv t_mirrored then NONE else SOME (sel, t') end)
                |> distinct (op aconv o apply2 #2)
                |> map (fn (sel, t') =>
                  let val (r'', k'', _) = check_first_use ctxt t'
                  in ((Exn.map_res (#1 o mirror_at sel) r, r''), k'') end);
          in ((Exn.map_res mirror r, r'), (k, k'), m + m', others) end) ());
    val marked_heads = (case orders of SOME (Exn.Res (_, _, m, _)) => m | _ => 0);
    (*P4 is asserted only where C0 took no first-use type in either order (13.5 T3); elsewhere the
      reading in the other order is recorded*)
    val order_lines =
      (case orders of
        SOME (Exn.Res ((_, r'), (k, k'), _, _)) =>
          if k = 0 andalso k' = 0 then []
          else
            [s ^ ", in the other order (P4 not asserted: first use took a type)",
             "  new:   " ^ pr r',
             "  first-use types taken: " ^ string_of_int k ^ " as written, " ^
               string_of_int k' ^ " in the other order"]
      | _ => []);
    (*asserted only where C0 takes no first-use type in either of the two orders compared;
      13.5 T3: every other order too*)
    fun order () =
      (case orders of
        SOME (Exn.Res (results, (0, k'), _, others)) =>
          (if k' = 0 then differ results else NONE)
          |> (fn NONE =>
                get_first (fn (results', k'') => if k'' = 0 then differ results' else NONE) others
              | failure => failure)
      | SOME (Exn.Res _) => NONE
      | SOME (Exn.Exn exn) => Exn.reraise exn
      | NONE => NONE);

    (*P5: a term of the batch that shares nothing with the text does not change its reading*)
    fun batch () =
      (case extra of
        NONE => NONE
      | SOME s' =>
          differ (reading,
            Exn.result (fn () => nth (Syntax.read_terms new [s', text src]) 1) ()));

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
    (order_lines,
      map_filter failed
        (("P2", plain) ::
          (if guard then []
           else
            [("P10", stable), ("P4", order)] @
            [("P5", batch), ("P6", declared), ("T14 (d)", takes_over),
             ("a marked parameter has no head", fn () =>
                if marked_heads = 0 then NONE
                else
                  SOME ["a parameter that gives no type has a head after a pass: " ^
                    string_of_int marked_heads])])))
  end;

(*a term that shares nothing with a text and needs a coercion, read before it: where the context
  has sqrt, one that marks a parameter as giving no type, so that P5 also covers a pass after a
  mark*)
fun unrelated ctxt =
  if can (Proof_Context.read_const {proper = true, strict = false} ctxt) "sqrt"
  then SOME "even p5w \<and> sqrt p5w = 2"
  else if can (Syntax.read_typ ctxt) "real" then SOME "inverse (2::nat) = (1::real)"
  else NONE;


(** the tests **)

(*the two readings of each text*)
fun readings mode pr ctxt texts =
  texts |> map (fn src =>
    reading_case ctxt (pr ctxt)
      (Input.string_of src, fn ctxt' => Syntax.read_term (mode ctxt') (text src)));

(*the lines of a test, then those that the properties of texts add, and the failed properties;
  P5 with the unrelated term of the context*)
fun with_properties ctxt texts lines =
  let val results = map (text_properties ctxt (unrelated ctxt)) texts
  in (lines @ maps #1 results, maps #2 results) end;

(*default mode, with the properties*)
fun compare_all ctxt name texts =
  recorded ctxt name (fn ctxt => with_properties ctxt texts (readings I show ctxt texts));

(*the whole text of the engine's error on each text, or its reading (12)*)
fun compare_errors ctxt name srcs =
  check_lines ctxt name (fn ctxt' =>
    srcs |> maps (fn src =>
      Input.string_of src ::
        (case read (engine true ctxt') src of
          Exn.Exn (ERROR msg) => map (prefix "  ") (split_lines msg)
        | result => ["  " ^ string_of_result (show ctxt') result])));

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

(*the counts that infer (Coercion_Inference.infer_counts or infer_operation_counts) gives of the
  engine's solver on terms, on the batch that Syntax.check_terms makes of them; none when plain
  type inference reads them, or when the engine's error comes before its solver.  Also any other
  result of the engine on that batch (Coercion_Inference.trace_text)*)
fun solver_counts infer ctxt ts0 =
  let
    val new = engine true ctxt;
    val (_, raw) = Proof_Context.prepare_sorts new ts0;
    val (ts, ps) = Type_Infer_Context.prepare_positions new raw;
  in infer new (ts @ map (Logic.mk_type o snd) ps) end;

fun term_counts ctxt =
  commas o map (fn (name, n) => string_of_int n ^ " " ^ name) o
    solver_counts Coercion_Inference.infer_counts ctxt;

fun counts ctxt src = term_counts ctxt [Syntax.parse_term (engine true ctxt) (text src)];

fun compare_counts ctxt name srcs =
  check_lines ctxt name (fn ctxt =>
    maps (fn src => [Input.string_of src, "  " ^ counts ctxt src]) srcs);

end;
