(*  Title:      contrib/coercion/tests/Tests/prototype_audit.ML

The audit of R1 (ai-artifacts/COERCION_PLAN.md 11.8; the design draft's 4.5).  Each text with
nodes is read with both solvers and in both orders of its conjuncts (P4's mirror), and four things
are checked:
1. a text that the solver reads is read as E(C) relative to the choices made before the
   decisions, solved from scratch by the reference solver (aconv);
2. plain E(C), read by the engine where the solver ran (it read the text or ended in its error),
   has the outcome recorded for the text; where it differs from the reading, the case of the
   draft's 6.4 or 6.5 is named (a text that the attempt of 7.1 reads is covered by (X1));
3. (X1) at stage 0 and in the attempt of 7.1, and (X2) at -100, against ordinary type inference
   (Type_Infer_Context.infer_types) of E(C) written as a term (Deferred_Node.explicit), its
   redexes contracted;
4. a text with a reading written by hand reads so.
Failures of 1 and 3 fail the test; the outcomes of 2 and 4 are recorded.  For the negative
controls (kinds that break a guarantee) the failures of 3 are recorded instead.
*)

signature PROTOTYPE_AUDIT =
sig
  type setup =
   {batch: Proof.context -> term -> term list,
    hand: (string * string) list,
    cases: (string * string) list,
    expected: (string * string) list}
  val audit: Proof.context -> setup -> string -> Input.source list -> unit
  val controls: Proof.context -> setup -> string -> Input.source list -> unit
end;

structure Prototype_Audit: PROTOTYPE_AUDIT =
struct

(*batch: the batch of a parsed text, as the checks after -200 see it; by label (the text, with
  " (mirrored)" for the other order): hand, E(C) written by hand for a text whose error comes while
  a node is undecided; cases, the case of the draft's 6.4 or 6.5 where plain E(C) differs;
  expected, the reading written by hand (check 4)*)
type setup =
 {batch: Proof.context -> term -> term list,
  hand: (string * string) list,
  cases: (string * string) list,
  expected: (string * string) list};

val solvers = ["reference", "fast"];

type audit_reading =
 {reading: term list Exn.result, inference: string,
  decisions: (int list * term) list, failed: int list list, refined: (int list * typ) list,
  relative: (unit -> term list) option, plain: (unit -> term list option) option};

fun result_string ctxt (Exn.Res ts) = Prototype_Readings.show ctxt (hd ts)
  | result_string _ (Exn.Exn (ERROR msg)) = "ERROR " ^ hd (split_lines msg)
  | result_string _ (Exn.Exn exn) = "EXCEPTION " ^ Runtime.exn_message exn;

fun same ctxt (r, r') = Prototype_Readings.same_result ctxt (Exn.map_res hd r, Exn.map_res hd r');

fun same_terms (Exn.Res ts, Exn.Res us) = eq_list (op aconv) (ts, us)
  | same_terms _ = false;

(*stage 0: the standard check with the coercions off (11.3)*)
val stage0 = Deferred_Node.infer_types;

fun ordinary ctxt ts = Exn.result (Type_Infer_Context.infer_types ctxt) ts;

(*E(C) written as a term read by ordinary type inference, its redexes contracted afterwards*)
fun ordinary_explicit ctxt ec =
  Exn.map_res (map Deferred_Node.contract_explicit) (ordinary ctxt ec);

(*the lines recorded for a text in one order, and the failures*)
fun audit_order ctxt ({batch, hand, cases, expected}: setup) controls (label, t) =
  let
    val on = Config.put Coercion_Inference.coercion_legacy false ctxt;
    val off = Config.put Subtyping.coercion_enabled false on;
    val b = batch on t;
    val hand_batch =
      Option.map (fn h => batch on (Syntax.parse_term on h)) (AList.lookup (op =) hand label);
    fun failure check msg = label ^ ": " ^ check ^ ": " ^ msg;
    (*check 3, (X1): a reading of the inference that handles nodes is ordinary type inference's
      reading of E(C)*)
    fun x1 name ({reading, decisions, refined, ...}: audit_reading) =
      (case reading of
        Exn.Res _ =>
          (case Deferred_Node.explicit on decisions refined b of
            SOME ec =>
              let val r = ordinary_explicit on ec in
                if same on (reading, r) then []
                else
                  [failure "(X1)" (name ^ " reads " ^ result_string on reading ^
                    ", ordinary type inference reads E(C) " ^ result_string on r)]
              end
          | NONE => [failure "(X1)" (name ^ " reads a text with an undecided node")])
      | _ => []);
    val r0 = Coercion_Inference.audit_reading stage0 off b;
    val x1_stage0 = x1 "stage 0" r0;

    fun by_solver solver =
      let
        val ctxt' = Config.put Coercion_Inference.solver solver on;
        val r as {reading, inference, decisions, refined, relative, plain = plain_reading, ...} =
          Coercion_Inference.audit_reading Coercion_Inference.infer ctxt' b;
        val name = solver ^ " solver";
        (*check 1*)
        val check1 =
          (case relative of
            SOME f =>
              let val rel = Exn.result f () in
                if same_terms (reading, rel) then []
                else
                  [failure "check 1" (name ^ " reads " ^ result_string on reading ^
                    ", E(C) relative to the choices reads " ^ result_string on rel)]
              end
          | NONE => []);
        (*check 3: (X1) in the attempt; (X2)*)
        val x1_attempt = if inference = "attempt" then x1 "the attempt" r else [];
        val written = Deferred_Node.explicit on decisions refined b;
        val hand_unneeded =
          if is_some hand_batch andalso is_some written then
            [failure "check 2" "E(C) is written by hand, but every node has a decision"]
          else [];
        val x2 =
          (case
            (case hand_batch of
              SOME hb => SOME (ordinary on hb)
            | NONE => Option.map (ordinary_explicit on) written)
           of
            SOME (r' as Exn.Res _) =>
              if same on (reading, r') then []
              else
                [failure "(X2)" (name ^ " reads " ^ result_string on reading ^
                  ", ordinary type inference reads E(C) " ^ result_string on r')]
          | _ => []);
        (*check 2, where the solver ran: NONE where it did not ((X1) covers the attempt's
          readings); SOME NONE where a node has no decision*)
        val plain =
          (case (hand_batch, plain_reading) of
            (SOME hb, _) => SOME (SOME (Exn.result (Coercion_Inference.infer ctxt') hb))
          | (NONE, SOME f) =>
              SOME
                (case Exn.result f () of
                  Exn.Res NONE => NONE
                | Exn.Res (SOME ts) => SOME (Exn.Res ts)
                | Exn.Exn exn => SOME (Exn.Exn exn))
          | (NONE, NONE) => NONE);
        val plain_line =
          (case plain of
            NONE =>
              if inference = "attempt" andalso Exn.is_res reading
              then "not read: the attempt reads the text (X1)"
              else "not read: the error comes before the solver's node table"
          | SOME NONE => "none: a node is undecided"
          | SOME (SOME p) =>
              if same on (reading, p) then "same"
              else (case p of Exn.Res _ => "reads " | _ => "") ^ result_string on p);
        val differs =
          (case plain of SOME (SOME p) => not (same on (reading, p)) | _ => false);
        (*check 4: the text's reading against the one written by hand, read with the coercions
          off, both after every check*)
        val check4 =
          (case AList.lookup (op =) expected label of
            SOME e =>
              let
                val full = Exn.result (fn () => [Syntax.check_term ctxt' t]) ();
                val e' =
                  Exn.result (fn () =>
                    [Syntax.read_term (Config.put Subtyping.coercion_enabled false ctxt) e]) ();
              in
                if same on (full, e') then ["  by hand: " ^ e]
                else ["  by hand: " ^ e ^ ": differs, " ^ result_string on full]
              end
          | NONE => []);
      in
       {lines =
          ["  reading: " ^ result_string on reading, "  plain E(C): " ^ plain_line] @
          (if differs then
            ["  case: " ^ the_default "(none named)" (AList.lookup (op =) cases label)]
           else []) @ check4,
        failures =
          check1 @ x1_attempt @ hand_unneeded @
          (if controls then [] else x2) @
          (if differs andalso not (AList.defined (op =) cases label) then
            [failure "check 2" "plain E(C) differs and no case of 6.4 or 6.5 is named"]
           else []) @
          (if not differs andalso AList.defined (op =) cases label then
            [failure "check 2" "a case is named, but plain E(C) does not differ"]
           else []),
        controlled = if controls then x2 else []}
      end;
    val results = map by_solver solvers;
    val lines = #lines (hd results);
    val disagree =
      if forall (fn r => #lines r = lines) results then []
      else [failure "solvers" "the two solvers' outcomes differ"];
  in
   {lines = label :: lines @ map (prefix "  ") (if controls then x1_stage0 else []),
    failures =
      (if controls then [] else x1_stage0) @ maps #failures results @ disagree,
    controlled = distinct (op =) (maps #controlled results)}
  end;

fun gen_audit controls ctxt setup name srcs = Prototype_Readings.recorded ctxt name (fn ctxt =>
  let
    val on = Config.put Coercion_Inference.coercion_legacy false ctxt;
    fun orders src =
      let
        val s = Input.string_of src;
        val t = Syntax.parse_term on (Syntax.implode_input src);
        val t' = Prototype_Readings.mirror t;
      in (s, t) :: (if t' aconv t then [] else [(s ^ " (mirrored)", t')]) end;
    val results = map (audit_order ctxt setup controls) (maps orders srcs);
  in
    (maps (fn r => #lines r @ map (prefix "  ") (#controlled r)) results,
      maps #failures results)
  end);

val audit = gen_audit false;
val controls = gen_audit true;

end;
