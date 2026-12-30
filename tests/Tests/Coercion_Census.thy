theory Coercion_Census
  imports Coercion_Prototype_T11
begin

text \<open>T13, the census (plan 10.3): with the option \<open>coercion_census\<close> set, the check reads each batch
  by both inferences, returns the reading of the current setting, and records each batch they
  read differently, with its category.  The records are the same under both settings, carry no
  markup, and are compared with \<open>census_t13.txt\<close>, without their times and with the position
  written as "this command" when it is the one of this command.  Pattern mode compares without the
  beta normalization of stage 0.  The node batch uses a stand-in kind of T11: the engine reads it
  under either setting, and the census records a fixed error for the original (11.7).  The first
  record of a session removes the \<open>.census\<close> files that an earlier build left in its directory
  and nothing else.  The test runs on Linux only, where the census is supported
  (\<open>etc/options\<close>).\<close>

context
  fixes G :: "'a grp" and M :: "'a mon" and x :: 'a and ff :: "('a grp \<Rightarrow> bool) \<Rightarrow> bool"
    and P_int :: "int \<Rightarrow> bool" and xs :: "'b list" and q :: rat
    and r :: real and n0 :: nat and z0 :: real and p :: pt
    and m0 :: nat
begin

ML_val \<open>
local

val pattern = Proof_Context.set_mode Proof_Context.mode_pattern;
(*X fixed in the body of a proof, without a type, as by obtain: its internal name is not X*)
val body_X =
  Variable.set_body true #> Proof_Context.add_fixes [(\<^binding>\<open>X\<close>, NONE, NoSyn)] #> #2;
(*u of a type variable the context declares with a class sort*)
val declared_u =
  Proof_Context.add_fixes
    [(\<^binding>\<open>u\<close>, SOME \<^typ>\<open>'e::real_normed_vector\<close>, NoSyn)] #> #2;

val batches =
 [(I, [\<open>ff (\<lambda>H :: 'a mon. units H = {})\<close>]),  (*names*)
  (pattern, [\<open>ff (\<lambda>H :: 'a mon. units H = {})\<close>]),  (*changed: the redexes in pattern mode*)
  (I, [\<open>0 < sqrt (m - 1) \<and> P_int m\<close>]),  (*changed*)
  (I, [\<open>2 * pi * k = r \<and> k \<in> {- int m0..int m0}\<close>]),
    (*changed, a free variable: int for the original, real by its first use for the engine (the
      shape of Bernoulli_Zeta.thy:104 of the AFP)*)
  (body_X, [\<open>\<And>n. 2 * pi * X n = r \<and> X n \<in> {- int m0..int m0}\<close>]),
    (*changed, a variable fixed in a proof body, as by obtain*)
  (I, [\<open>2 * pi * k = r \<and> k \<in> {- int m0..int m0} \<and> length zs < m0\<close>]),
    (*changed, a remaining parameter*)
  (I, [\<open>norm v \<le> j - 1 \<and> P_int j\<close>]),  (*changed, a remaining parameter of a class*)
  (I, [\<open>norm (w :: 'd :: real_normed_vector) \<le> j - 1 \<and> P_int j\<close>]),
    (*changed, a sort written in the text*)
  (declared_u, [\<open>norm u \<le> j - 1 \<and> P_int j\<close>]),
    (*changed, a sort the context declares: no sort printed*)
  (I, [\<open>G = M\<close>]),  (*gain*)
  (I, [\<open>on_real (dot_px p)\<close>]),  (*gain: a node; the original has no reading*)
  (I, [\<open>(k::int) < length xs \<Longrightarrow> xs ! k = y1\<close>]),  (*loss*)
  (I, [\<open>units (id G) = {}\<close>, \<open>inverse n0 = z0\<close>]),  (*gain, a batch of two*)
  (I, [\<open>x2 = q \<and> x2 = r\<close>]),  (*gain: the engine reads it by the first use of x2*)
  (I, [\<open>x2 = q \<and> x2 = True\<close>]),  (*both errors: no record*)
  (I, [\<open>\<forall>H. is_grp H \<and> x \<in> units H\<close>]),  (*the same reading: no record*)
  (I, [\<open>x \<in> units M\<close>])];  (*read by plain type inference: no record*)

fun read ctxt (prepare, srcs) =
  Exn.result (fn () => Syntax.read_terms (prepare ctxt) (map Syntax.implode_input srcs)) ();

fun same (Exn.Res ts, Exn.Res us) = eq_list (op =) (ts, us)
  | same (Exn.Exn exn1, Exn.Exn exn2) = Runtime.exn_message exn1 = Runtime.exn_message exn2
  | same _ = false;

(*the records without their times, the position as "this command" when it is the one of this
  command; whether they contain markup*)
fun records dir ctxt =
  let
    val text =
      File.read (dir + Path.basic (Session.get_name ()) +
        Path.basic (Context.theory_long_name (Proof_Context.theory_of ctxt) ^ ".census"));
    val here = Position.thread_data ();
    val this_command =
      "position: " ^ the_default "" (Position.file_of here) ^ ":" ^
        the_default "" (Option.map string_of_int (Position.line_of here));
    fun clean line =
      (case space_explode " " line of
        [side, _, "us:"] => unsuffix "," side ^ ":"
      | _ => if line = this_command then "position: this command" else line);
  in (map clean (split_lines text), Protocol_Message.clean_output text <> text) end;

(*under one setting: the records, whether they contain markup, and the batches whose reading
  differs from the one without the census*)
fun census_run dir legacy ctxt =
  let
    val ctxt' = Config.put Coercion_Inference.coercion_legacy legacy ctxt;
    val ctxt'' = Config.put Coercion_Inference.census (File.standard_path dir) ctxt';
    val changed =
      batches |> map_filter (fn batch =>
        if same (read ctxt' batch, read ctxt'' batch) then NONE
        else SOME (commas (map Input.string_of (#2 batch))));
  in (records dir ctxt, changed) end;

in

val _ =
  if ML_System.platform_is_linux then
    Prototype_Readings.recorded_once \<^context> "census_t13.txt" (fn ctxt =>
      Isabelle_System.with_tmp_dir "census" (fn dir =>
        let
          val ((legacy_records, legacy_markup), legacy_changed) =
            census_run (dir + Path.basic "legacy") true ctxt;
          val engine_dir = dir + Path.basic "engine";
          val session_dir = engine_dir + Path.basic (Session.get_name ());
          val _ = Isabelle_System.make_directory session_dir;
          val _ = File.write (session_dir + Path.basic "old.census") "";
          val _ = File.write (session_dir + Path.basic "kept.txt") "";
          val ((engine_records, engine_markup), engine_changed) =
            census_run engine_dir false ctxt;
          val left = File.read_dir session_dir;
        in
          (legacy_records,
            map (prefix "The census changes the reading of stock: ") legacy_changed @
            map (prefix "The census changes the reading of the engine: ") engine_changed @
            (if legacy_records = engine_records then []
             else ["The records differ under the two settings"]) @
            (if legacy_markup orelse engine_markup then ["The records contain markup"] else []) @
            (if member (op =) left "old.census" orelse not (member (op =) left "kept.txt")
             then ["The first record did not remove exactly the earlier records"] else []))
        end))
  else ();

end
\<close>

end

end
