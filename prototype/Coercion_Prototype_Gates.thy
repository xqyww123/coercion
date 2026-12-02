theory Coercion_Prototype_Gates
  imports Coercion_Prototype_T14_Counts
begin

text \<open>The two timed cost gates of 13.4 of the plan, on the incremental solver.  Not part of the
  tests: the times vary, and the machine must be idle.  The measurements are written to
  \<open>timing_gates.txt\<close>; a ratio above its bound is an error.

  A time is the median of 5 samples after one run that is not measured; a sample repeats the
  call until 20 ms have passed.  The samples of the two sides of a ratio alternate, so that both
  see the same load.  The terms are built beforehand.

  Gate 1: the engine on a text T against plain type inference on T*, which is the engine's
  reading with every type replaced by \<open>dummyT\<close>; at most 4 times, for every family of
  \<open>T14_Families\<close> that has a reading, at N = 10, 30, 100, 300, 1000.

  Gate 2: the whole check with the prototype against the whole check with stock, on families 1
  and 4 and on family 1 with a view between stand-ins; at most 2 times, at N = 30, 100, 300,
  1000.  Where one check with stock takes more than 10 seconds, only the prototype is timed.

  Recorded without a bound: the whole check of a text T against the whole check of T*, both with
  the prototype, for the families and sizes of gate 1.  This is what leaving the coercions to the
  engine costs against writing them.\<close>

ML \<open>
structure Gates =
struct

fun elapsed f =
  let
    val start = Timing.start ();
    val _ = f ();
  in Time.toReal (#elapsed (Timing.result start)) end;

(*seconds for one call of f*)
fun sample f =
  let
    fun repeat n total =
      if total >= 0.02 then total / real n else repeat (n + 1) (total + elapsed f);
  in repeat 0 0.0 end;

(*the times of f and of g, their samples alternating*)
fun times2 f g =
  let
    val _ = (f (); g ());
    val samples = map (fn _ => (sample f, sample g)) (1 upto 5);
    fun median sel = nth (sort Real.compare (map sel samples)) 2;
  in (median #1, median #2) end;

fun milliseconds t = Real.fmt (StringCvt.FIX (SOME 3)) (1000.0 * t) ^ " ms";
fun times r = Real.fmt (StringCvt.FIX (SOME 2)) r;

(*a measurement: its line, and whether the ratio is within the bound, if there is one*)
fun compare bound name n (what, f) (what', g) =
  let
    val (t, t') = times2 f g;
    val ratio = t / t';
    val within = (case bound of NONE => true | SOME b => ratio <= b);
  in
    (name ^ ", N = " ^ string_of_int n ^ ": " ^ what ^ " " ^ milliseconds t ^ ", " ^ what' ^ " " ^
      milliseconds t' ^ ", ratio " ^ times ratio ^ (if within then "" else "  ABOVE"),
     within)
  end;

val fast = Config.put Coercion_Prototype.solver "fast";

fun gate1 ctxt (name, term) n =
  let
    val t = term n;
    val engine = Coercion_Prototype.infer (fast ctxt);
  in
    (case try engine [t] of
      NONE => (name ^ ", N = " ^ string_of_int n ^ ": no reading", true)
    | SOME ts =>
        let val ts' = map (Term.map_types (K dummyT)) ts in
          if can (Type_Infer_Context.infer_types ctxt) ts' then
            compare (SOME 4.0) name n ("engine", fn () => ignore (engine [t]))
              ("plain inference", fn () => ignore (Type_Infer_Context.infer_types ctxt ts'))
          else (name ^ ", N = " ^ string_of_int n ^ ": plain inference does not read T*", true)
        end)
  end;

fun gate2 ctxt (name, term) n =
  let
    val t = term n;
    fun check new () =
      ignore (Syntax.check_term (Config.put Coercion_Prototype.enabled new (fast ctxt)) t);
    val limit = Time.fromSeconds 10;
  in
    if can (Timeout.apply limit (check false)) () then
      compare (SOME 2.0) name n ("prototype", check true) ("stock", check false)
    else
      (name ^ ", N = " ^ string_of_int n ^ ": prototype " ^
        milliseconds (#1 (times2 (check true) I)) ^ ", stock more than 10 s",
       true)
  end;

fun whole ctxt (name, term) n =
  let
    val t = term n;
    val new = Config.put Coercion_Prototype.enabled true (fast ctxt);
    fun check u () = ignore (Syntax.check_term new u);
    val none = (name ^ ", N = " ^ string_of_int n ^ ": no reading", true);
  in
    (case try (Syntax.check_term new) t of
      NONE => none
    | SOME u =>
        let val t' = Term.map_types (K dummyT) u in
          if can (Syntax.check_term new) t' then
            compare NONE name n ("the check of T", check t) ("the check of T*", check t')
          else none
        end)
  end;

fun run ctxt file =
  let
    val families = T14_Families.families ctxt;
    fun family prefix = the (find_first (String.isPrefix prefix o #1) families);
    val views =
      ("1 with a view between stand-ins", fn n =>
        T14_Families.conjs (map (fn k =>
          Const (\<^const_name>\<open>on_big\<close>, dummyT) $ Free ("c" ^ string_of_int k, \<^typ>\<open>small\<close>))
          (1 upto n)));
    (*each measurement is written when it is made*)
    val path = Prototype_Readings.file ctxt file;
    fun line text = File.append path (text ^ "\n");
    fun measured (result as (text, _)) = (line text; result);
    val _ = File.write path "";
    val _ = line "gate 1: the engine against plain type inference on its reading (at most 4)";
    val results1 =
      maps (fn fam => map (measured o gate1 ctxt fam) [10, 30, 100, 300, 1000]) families;
    val _ = line "gate 2: the whole check, the prototype against stock (at most 2)";
    val results2 =
      maps (fn fam => map (measured o gate2 ctxt fam) [30, 100, 300, 1000])
        [family "1 ", family "4 ", views];
    val _ = line "recorded: the whole check of a text against that of its reading written out";
    val _ = maps (fn fam => map (measured o whole ctxt fam) [10, 30, 100, 300, 1000]) families;
  in
    (case filter_out #2 (results1 @ results2) of
      [] => ()
    | failures => error (cat_lines ("Above the bound:" :: map #1 failures)))
  end;

end;
\<close>

ML_val \<open>Gates.run \<^context> "timing_gates.txt"\<close>

end
