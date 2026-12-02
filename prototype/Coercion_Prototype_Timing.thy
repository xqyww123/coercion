theory Coercion_Prototype_Timing
  imports Coercion_Prototype_Test2
begin

text \<open>How long the texts that end in the count guard take, stock and prototype apart, with the
  operation counts of the prototype.  Not a test: the times vary.\<close>

ML \<open>
fun timed_read ctxt new src =
  let
    val start = Timing.start ();
    val _ =
      Exn.result (fn () =>
        Syntax.read_term (Config.put Coercion_Prototype.enabled new ctxt)
          (Syntax.implode_input src)) ();
    val {elapsed, ...} = Timing.result start;
  in (if new then "new   " else "stock ") ^ Time.toString elapsed ^ "s  " ^ Input.string_of src end;

fun timed_all ctxt name srcs =
  File.write (Path.append (Resources.master_directory (Proof_Context.theory_of ctxt))
      (Path.basic name))
    (cat_lines (maps (fn src =>
      [timed_read ctxt false src, timed_read ctxt true src,
       "      " ^ Prototype_Readings.counts ctxt src]) srcs) ^ "\n");
\<close>

ML_val \<open>
timed_all \<^context> "timing_guard.txt"
 [\<open>f1 f1\<close>, \<open>x3 = [x3]\<close>, \<open>f1 (f1, f1)\<close>, \<open>f1 (f1, f1, f1)\<close>, \<open>f1 f1 f1\<close>, \<open>f1 (f1 f1)\<close>]
\<close>

end
