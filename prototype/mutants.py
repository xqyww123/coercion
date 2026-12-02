#!/usr/bin/env python3
"""Mutation checks of the prototype's tests.

Each copy of this directory has every theory renamed with a prefix, so that all copies load side
by side in one prover session.  A copy is one of:

  the control   no change: its tests must pass;
  a variant     only the defaults of the solver's configs changed: its tests must pass;
  a mutant      coercion_prototype.ML changed in one place (a mutant of the incremental solver also
                takes the defaults of the variant fast_check); it is caught when a test fails, and
                the plan's section 13.5 names the text that must catch it.

  mutants.py check               every mutation applies to the source exactly once
  mutants.py make DIR [NAME...]  write the copies (or only those named), and DIR/Mutants_CM.thy and
                                 DIR/Mutants_Main.thy, which import the two groups of tests of each
  mutants.py report DIR          after both theories were evaluated: what each copy's tests concluded

In a copy every test writes its outcome to a file (coercion_prototype_outcomes).  When the tests of
a copy wrote no outcome it did not load, which is no catch.
"""

import re
import shutil
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
SOURCE = "coercion_prototype.ML"
LOAD = "ML_file \\<open>prototype_readings.ML\\<close>\n"

# The test theories (each compares readings with its recorded files), in two groups: stock cannot
# merge the theories on Complex_Main with Coercion_Prototype_R4_Examples, which declares another
# map function of fun.
TESTS = {
    "CM": [
        "Coercion_Prototype_Test",
        "Coercion_Prototype_Test2",
        "Coercion_Prototype_Check",
        "Coercion_Prototype_R4_CM",
        "Coercion_Prototype_R4_Fun",
        "Coercion_Prototype_R4_Pattern",
        "Coercion_Prototype_R4_Precheck",
        "Coercion_Prototype_Merge",
        "Coercion_Prototype_R4_Ereal",
        "Coercion_Prototype_R5_Waiting",
        "Coercion_Prototype_R5_Merge_Cycle",
        "Coercion_Prototype_R5_Headset",
        "Coercion_Prototype_R5_Class",
        "Coercion_Prototype_Variables",
        "Coercion_Prototype_Path",
        "Coercion_Prototype_Order",
        "Coercion_Prototype_T14_Counts",
        "Coercion_Prototype_T14_Check",
        "Coercion_Prototype_T11",
    ],
    "Main": [
        "Coercion_Prototype_R4_Main",
        "Coercion_Prototype_R4_Examples",
    ],
}

# (name, what the mutant does, the text of the plan that must catch it, old, new)
MUTANTS = [
    ("control", "no change", "nothing: every test passes", "", ""),
    ("no_binder_rule", "no binder rule",
     "on Main, (λH. H) :: 'a grp ⇒ 'a mon (on Complex_Main no text catches it)",
     "                (case (A, dest_abs_under u) of",
     "                (case (A, NONE: (term list * term) option) of"),
    ("binder_ignores_constraints", "the binder rule ignores the constraints in between",
     "the types at the positions of a typed binder",
     """                        val st3 =
                          fold (fn Const (_, Type ("fun", [P, _])) => unify_eq env (P, A)
                            | _ => I) cs st2;""",
     "                        val st3 = st2;"),
    ("no_written_types", "no step 2b",
     "n < length xs ∧ (n::real) / 2 < 1",
     """          val st1 =
            written_types env
              (if fast then core_of o forced_fast env o start env Vartab.empty else forced env)
              ts st0;""",
     "          val st1 = st0;"),
    ("first_written_type", "step 2b takes the first written type of the walk",
     "(y::int)^2 mod (p::nat) = 0 ⟹ even (p::int) ⟹ y < p, both orders",
     """      (case Ws of
        [W] => unify_eq env (P, W) st
      | _ =>""",
     """      (case Ws of
        _ :: _ => unify_eq env (P, List.last Ws) st
      | _ =>"""),
    ("written_head_only", "step 2b takes the head of the written type with new parameters",
     "(xs :: real list) ≠ [] ∧ hd xs ≤ card A",
     "        [W] => unify_eq env (P, W) st",
     """        [W] =>
          (case (P, W) of
            (TVar _, Type (a, _)) => assign_head env P a st
          | _ => unify_eq env (P, W) st)"""),
    ("variables_from_prepared_types", "a variable's parameters are read from the prepared types",
     "0 < sqrt (hd ns - 1) ∧ P_int (hd ns)",
     "fun var_params (env: env) tye = Vartab.make_set (map #1 (params_of env tye (#var_types env)));",
     "fun var_params (env: env) _ =\n"
     "  Vartab.make_set (map #1 (params_of env Vartab.empty (#var_types env)));"),
    ("term_binding_as_variable", "a term binding counts as a variable",
     "0 < sqrt (n - ?x) ∧ P_int n under let ?x = 1",
     """        SOME (Type ("_polymorphic_", _)) => I""",
     """        SOME (Type ("_polymorphic_", _)) => cons T"""),
    ("c2_with_c3", "C2 and C3 assign together",
     "0 < sqrt (n div 2) ∧ P_int n",
     "        | 2 => is_var x andalso has_up x andalso not (exists is_var (reached (below G x)))",
     """        | 2 =>
            is_var x andalso has_up x andalso not (exists is_var (reached (below G x))) orelse
            has_up x andalso null (Pgraph.immediate_preds G x)"""),
    ("one_at_a_time", "the selected parameters are assigned one at a time",
     "x = q ∧ x = r, both orders",
     "    val choices = map (fn x => (x, candidates x)) selected;",
     "    val choices = map (fn x => (x, candidates x)) [hd selected];"),
    ("no_trial_for_plain_heads", "no fit trial for a head without type arguments",
     "(if b then p else q) = r (example 10)",
     "                else if is_some (attempt [(x, h)]) then h :: found",
     """                else if Graph.get_node (#closed env) h = 0 orelse
                  is_some (attempt [(x, h)]) then h :: found"""),
    ("no_fit", "no fit condition",
     "(if b then p else q) = r (example 10); M1 = M2",
     "                else if is_some (attempt [(x, h)]) then h :: found",
     "                else if true then h :: found"),
    ("condition3_sorts_only", "condition 3 looks at sorts only, not at head sets",
     "on_s (Q x); p = c ∧ p = m ∧ on_other p",
     None, None),
    ("condition3_skips_empty_sorts", "condition 3 of C1 skips parameters of the empty sort",
     "y = c ∧ on_other y with t2s; id y = c ∧ on_other y with t2s",
     """          forall (fn l => le (l, h)) lows andalso admits env h (sort_of x) andalso
          forall (leaves_room h) region)""",
     """          forall (fn l => le (l, h)) lows andalso admits env h (sort_of x) andalso
          forall (leaves_room h) (filter (not o null o sort_of) region))"""),
    ("region_direct_only", "the region of C1 is only the direct neighbours",
     "id y = c ∧ on_other y with t2s",
     "        val region = reached (below G x);",
     "        val region = reached (Pgraph.immediate_preds G x);"),
    ("obligation_at_once", "an obligation whose operator type is a parameter is resolved at once",
     "M A = 0 ∧ M ∈ Ms (example 6)",
     "      if Type_Infer.is_param xi then NONE",
     "      if false then NONE"),
    ("no_cons_rule", "no Cons-tail rule",
     "[r, i, y], both orders",
     "        val (u'', st6) = expect (coerce' andalso not literal_tail) (U, d) u' st5;",
     "        val (u'', st6) = expect coerce' (U, d) u' st5;"),
    ("cons_rule_misses_constraints", "the Cons-tail rule does not look under position constraints",
     "Cons r (Cons i (Cons y Nil)) and r # i # y # [], both orders",
     """fun strip_param_spine t =
  (case strip_param_constraints t of
    f $ u => strip_param_spine f $ u
  | t' => t');""",
     "val strip_param_spine = strip_param_constraints;"),
    ("guard_is_no_fit", "a fit trial takes the count guard for \"no fit\"",
     "f f must end in E6",
     """      (count trials 1; SOME (in_trial env (assign_all values) st))
        handle CLASH (code, msg) => if code = 6 then clash code msg else NONE;""",
     """      (count trials 1; SOME (in_trial env (assign_all values) st))
        handle CLASH _ => NONE;"""),
    ("no_waiting", "no waiting parts",
     "∀M∈Ms. M A = n",
     "      not (Vartab.defined waiting x) andalso",
     "      true andalso"),
    ("no_chosen_conflict", "no rule that reports an E2 or E3 as E4",
     "fc x ∧ fe y ∧ x = y with tc2u, te2u; x = a ∧ x = b",
     "        (case chosen_conflict upward bounds of",
     "        (case (chosen_conflict upward bounds; NONE) of"),
    ("no_closure", "the coercion graph is not closed after a theory merge",
     "a = c with a2b and b2c declared in two parents",
     """    val closed =
      fold (fn ((a, _), bs) => fold (fn b => Graph.add_edge_trans_acyclic (a, b)) bs)
        (Graph.dest graph) graph;""",
     "    val closed = graph;"),
    ("first_failure_in_order", "a failing round reports its first failing parameter",
     "z < 1 ∧ fcz z ∧ fpa x ∧ fpb x (E4 in this order under the mutation)",
     """                  (fn SOME (least as (code', _)) =>
                      SOME (if code < code' then failure else least)""",
     """                  (fn SOME (least as (_: int, _)) =>
                      SOME (if code < 0 then failure else least)"""),
    ("root_without_constraint_does_not_wait",
     "a waiting root that occurs in no constraint does not wait",
     "undefined x0 y0 = k0 ∧ P_real n0 (2 rounds instead of 4)",
     "    val U' = fold (fn x => Pgraph.default_node (x, ())) roots U;",
     "    val U' = (roots; U); val roots = filter (Pgraph.defined U) roots;"),
    ("conflict_names_whole_round", "the conflict of a round names every value of the round",
     "x = q ∧ x = r read in a batch with a term that shares nothing with it",
     "                  val (inside, outside) = List.partition (Vartab.defined part o #1) rest;",
     "                  val (inside, outside) = (part; (rest, []));"),
    ("c2_before_c1", "C2 comes before C1",
     "∀H∈S. units H = {} ⟶ H = K; sqrt y = 2 ∧ y ≤ card A",
     "  in first [1, 2, 3] end;",
     "  in first [2, 1, 3] end;"),
    ("path_step_reaches_target",
     "the first coercion of a path is taken to lead to the head on the right of the constraint",
     "on0 x with x :: (nat, int) t2, v2 :: ('a, 'b) t2 ⇒ ('a, nat) t1, v1 :: ('a, 'b) t1 ⇒ (nat, 'b) t0",
     "                  val tgt = Type (p, map substT Us);",
     "                  val tgt = Type (b, map substT Us);"),
    ("node_c1_in_waiting_part", "C1 selects in a waiting part",
     "T11, filter (λH. p0 ∈ dot_carrier H ∧ p0 = q0) Hs and filter (λH. K ∈ dot_subs H ∧ K = G) Hg "
     "(C1 gives the element type of ∈ nat, or 'a grp, before the field is decided: an error instead "
     "of real p0 ∈ gcarrier H and g2m K ∈ subs H)",
     "      not (Vartab.defined waiting x) andalso",
     "      (step = 1 orelse not (Vartab.defined waiting x)) andalso"),
    ("node_examined_while_constrained",
     "a node is examined while a parameter of its type, not only in its result part, is in a "
     "remaining subtype constraint",
     "T11, (λt. dot_ih t) ns (decided ih on ?c list; at the final type nat list the last check "
     "rejects it: E7 instead of the kind's \"not decided\")",
     "    fun blocked xi = Vartab.defined constrained xi orelse Vartab.defined waiting xi;",
     "    fun blocked xi = Vartab.defined waiting xi;"),
    ("node_final_answers_to_copy",
     "the answers of a final round are applied to its solved copy, which replaces the state",
     "T11, (λt. ldot_xpos t) (mk k) + r (the copy has made the node's result real: E7 instead of "
     "real_of_int (xpos (mk k)) + r)",
     "      in final_round env ops batch copy st end}",
     "      in final_round env ops batch copy (map_nodes (K (#nodes st)) copy) end}"),
    ("node_choose_with_decide", "a final round applies its Choose answers with its Decide answers",
     "T11, vmul ((λt. ldot_val t) (mk k)) y1 (gmul is applied with pval: E7 instead of "
     "pval (mk k) * y1)",
     "      (apply decides st",
     "      (apply (decides @ chooses) st"),
    ("node_examine_final_per_node", "a final round calls examine_final once per node, not per kind",
     "T11, on_real ((λt. ldot_xpos t) (mk k) + r) ∧ on_real ((λt. ldot_xpos t) (mk j) + r2) "
     "(1 learning run; under the mutation one per node, and the stand-in's learning run for one "
     "node, with both heads of its kind in the batch, answers Wait: the kind's \"not decided\")",
     "        ids' ~~ examine_final ctxt memo counts tye nodes (batch ids') kind ids');",
     "        ids' ~~ maps (fn i => examine_final ctxt memo counts tye nodes (batch ids') kind [i]) "
     "ids');"),
    ("node_stage0_answers_one_by_one",
     "stage 0 applies the first answer of a final round and asks again",
     "T11, vmul x1 y1 = vadd x1 y1 and its swap, strategy all, coercions on and off (read as under "
     "strategy one instead of the kind's Clash report; on changes too: the attempt at -101 is the "
     "same inference)",
     "             (fn chosen => fn () => List.app (uncurry decide) chosen) ids ();",
     "             (fn chosen => fn () => uncurry decide (hd chosen)) ids ();"),
    ("node_no_marking", "no marking",
     "T11, tsel0 (str (dot_px p) n) r = r (counts: 2 solves and 1 final round instead of 1 solve "
     "and 0 final rounds)",
     "          (SOME j, Inttab.update (j, (entry, Open (stamp, true))) nodes')",
     "          (SOME j, Inttab.update (j, (entry, Open (stamp, false))) nodes')"),
    ("node_args_without_inner_decisions", "args () does not write out the inner decided nodes",
     "T11, tsel (str (dot_px p) n) r = r (the term kind's key is str (px p) n; it sees "
     "str (dot_px p) n: \"not decided\")",
     "    (write_batch nodes NONE (K false) (K (curry Term.list_comb))",
     "    (write_batch (Inttab.map (K (fn (entry, Done _) => (entry, Open (NONE, false)) | e => e)) nodes)\n"
     "      NONE (K false) (K (curry Term.list_comb))"),
    ("node_keeps_own_insertion_points", "a decided node keeps the insertion points of its own operands",
     "T11, vmul n r (real n * r, one coercion on n; the own insertion point of n adds a second one)",
     "                  else write (subst_args i args app)",
     "                  else write (subst_args i (#2 (dest_spine spine)) app)"),
    ("node_var_head_to_learning_run",
     "batch () keeps the Var head of an undecided node of another kind",
     "T11, learning runs of vmul ((λt. ldot_val t) (mk k)) y1 and of "
     "vmul ((λt. ldot_val t) (mk k)) y1 = r ∧ sqrt n = 0 (0 calls of the var kind in learning runs; "
     "?vmul reaches the learning run: the var kind is called there, or \"Unbound schematic "
     "variable\")",
     "      if asked i then Term.list_comb (h, args)",
     "      if asked i orelse is_Var h then Term.list_comb (h, args)"),
    ("node_no_memo", "no memo",
     "T11, (λt. ldot_xpos t) (mk k) + r (1 learning run; 2 under the mutation)",
     "    (case find_first remembered (! memo) of",
     "    (case find_first remembered [] of"),
    ("node_no_last_check", "no last check",
     "T11, tsel (str2 (vmul a1 b1)) r = r ∧ sqrt k0 = 0 (E7; under the mutation "
     "sop_d (str2 (gmul a1 b1)) r = r ∧ sqrt (real k0) = 0)",
     "\n            |> with_nodes ? tap (last_check env ts')",
     ""),
    ("node_result_only_not_waiting",
     "the parameters only in the result part of an undecided node are no waiting roots",
     "T11, (λt. ldot_xpos t) (mk k) + r (the result is made real before the final round)",
     "      maps (result_only env (#tye st) o node_entry st) (open_nodes (#nodes st));",
     "      [];"),
    ("node_examined_at_every_fixpoint",
     "a ready node is examined again at every fixpoint, whether or not its type changed",
     "T11, the counts of ?vone = Gn ∧ sqrt k0 = 0 (more examinations)",
     "      marked orelse stamp <> SOME (norm_typ tye headT)",
     "      true"),
    ("node_decided_term_not_instantiated",
     "a decided term is used at its own type, not at a new instance of it",
     "T11, dot_mem xs r and vmul n r",
     "    val (([t'], _), st1) = instance fresh_walk ([t], []) st;",
     "    val (t', st1) = (t, st);"),
    ("node_inactive_kinds_looked_up", "inactive kinds are looked up",
     "T11, readings_t11_inactive.txt (calls of recognize)",
     "  Symtab.fold_rev (fn (name, kind) => #active kind ctxt ? cons (name, kind))",
     "  Symtab.fold_rev (fn (name, kind) => cons (name, kind))"),
    ("node_batch_hides_own_nodes",
     "batch () also replaces the nodes of the kind that asks by free variables",
     "T11, (λt. ldot_xpos t) (mk k) + r (the learning run finds none of its heads)",
     "      if asked i then Term.list_comb (h, args)",
     "      if false then Term.list_comb (h, args)"),
    ("node_decision_permission", "the application of a decision is generated with coercions permitted",
     "T11, bsel (dot_mem xs r) (an error, as its E(C); under the mutation bsel (mem (map real xs) r))",
     "      generate_by env false coerce (Term.betapplys (t', map_index (arg_placeholder i) argTs)) st1;",
     "      generate_by env false true (Term.betapplys (t', map_index (arg_placeholder i) argTs)) st1;"),
    ("node_marking_stops_at_decided", "the marking stops at a decided node",
     "T11, the counts of tsel0 (str2 (tsel1 (str3 (px p)) (dot_f H))) r = r ∧ at_mon H w ∧ sqrt k0 = 0 "
     "(1 solve and 0 final rounds; under the mutation 2 solves and 1 final round)",
     "            SOME ({parent, ...}, Done _) => up (j :: passed) parent",
     "            SOME (_, Done _) => (NONE, passed)"),
    ("node_no_path_compression", "no path compression",
     "T14 (a), family 8g (deferred nodes looked at per constraint)",
     "  in (p, fold (fn k => Inttab.map_entry k (apfst point)) passed nodes) end;",
     "  in (p, nodes) end;"),
    ("node_stage0_no_wake", "the inference of 11.3 does not look at the nodes of a bound parameter",
     "T11, the counts of (λt. dot_px t) p = n (read by the attempt; 0 final rounds, 1 under the "
     "mutation)",
     "          if Vartab.is_empty (! waiting) then []",
     "          if true then []"),
    ("node_refine_renames_type",
     "a Refine unifies the type of the node first: one it already satisfies renames its parameters",
     "T11, readings_t11_refine.txt, ?vone = Gn ∧ sqrt k0 = 0 with t11_refine_again (the solver "
     "examines ?vone without end: the time limit instead of one_ng = Gn ∧ sqrt (real k0) = 0)",
     "  in unify_eq env (U', #headT (node_entry st i)) st1 end;",
     "  in unify_eq env (#headT (node_entry st i), U') st1 end;"),
    ("node_stage0_refine_renames_type", "stage 0 unifies the type of the node first at a Refine",
     "T11, readings_t11_refine.txt, ?vone = Gn with t11_refine_again, coercions on and off (the time "
     "limit instead of one_ng = Gn)",
     "      in unify (U', #headT (#1 (the (Inttab.lookup (! nodes) i)))) end;",
     "      in unify (#headT (#1 (the (Inttab.lookup (! nodes) i))), U') end;"),
    ("node_arguments_after_coercions",
     "the arguments of a decided node are put back after its markers are written",
     "T11 R1, dot_mem fs (λn::nat. n) (mem fs (λx. real ((λn. n) x)) against E(C)'s "
     "mem fs (λn. real n))",
     "                  else write (subst_args i args app)",
     "                  else subst_args i (map write args) (write app)"),
    ("node_operand_inherits_head_entry", "inside a node's operand the head's entry is inherited",
     "T11, prd (dot_f (if b then G else M)) (an error instead of prd (mf (if b then g2m G else M)))",
     "        val (u', U, st2) = gen bs (if of_node then coerce else coerce') parent u st1;",
     "        val (u', U, st2) = gen bs coerce' parent u st1;"),
    ("node_generation_looks_up_without_nodes", "the generation looks up heads in a batch without a node",
     "T11, readings_t11_inactive.txt (the calls of recognize on on_real (pn n), the kinds on)",
     "          val env = make_env ctxt (if with_nodes then kinds else []) memo counts ts;",
     "          val env = make_env ctxt kinds memo counts ts;"),
    ("auto_forgets_chosen",
     "the incremental solver takes over without the parameters that the sweeps chose",
     "T14 (d): the text is still to be found",
     "                 solve_by env (nodes_of reference_nodes) (fn p => point := at p) st",
     "                 solve_by env (nodes_of reference_nodes)\n"
     "                   (fn (n, _, st) => point := at (n, Vartab.empty, st)) st"),
    ("auto_restarts_rounds", "the incremental solver takes over at round 0",
     "T14 (d): the text is still to be found",
     "                 solve_by env (nodes_of reference_nodes) (fn p => point := at p) st",
     "                 solve_by env (nodes_of reference_nodes)\n"
     "                   (fn (_, chosen, st) => point := at (0, chosen, st)) st"),
    ("auto_counts_twice",
     "the counts are not put back when the incremental solver takes over",
     "T11, the counts of vmul ((λt. ldot_val t) (mk k)) y1 = r ∧ sqrt n = 0",
     "                   handle OVER_BUDGET => (budget := ~1; #2 (! point) (); incremental ()))",
     "                   handle OVER_BUDGET => (budget := ~1; incremental ()))"),
]


def condition3_sorts_only(text):
    old = "admits env g (sort_of p) andalso forall (fn u => le (g, u)) ups"
    assert text.count(old + ")") == 1 and text.count(old + "')") == 1, "condition3_sorts_only"
    return text.replace(old + ")", "admits env g (sort_of p))") \
               .replace(old + "')", "admits env g (sort_of p))")


def replace_all(name, text, pairs):
    for old, new in pairs:
        assert text.count(old) == 1, f"{name}: {old[:60]}"
        text = text.replace(old, new)
    return text


def counters_count_parameters(text):
    return replace_all("counters_count_parameters", text, [
        ("""           map_counter y (fn (c1, c2, c3) => (if has lower x then c1 + 1 else c1, c2, c3 + 1));
           if c2_property x then c2_change y 1 else ();""",
         """           if exists (fn id' => id' <> id andalso
               Inttab.lookup (! held) id' = SOME (x, y)) (ends succs x) then ()
           else
             (map_counter y (fn (c1, c2, c3) => (if has lower x then c1 + 1 else c1, c2, c3 + 1));
              if c2_property x then c2_change y 1 else ());"""),
        ("""           map_counter y (fn (c1, c2, c3) => (if has lower x then c1 - 1 else c1, c2, c3 - 1));
           if c2_property x then c2_change y ~1 else ())""",
         """           if exists (fn id' => Inttab.lookup (! held) id' = SOME (x, y))
               (ends succs x) then ()
           else
             (map_counter y (fn (c1, c2, c3) => (if has lower x then c1 - 1 else c1, c2, c3 - 1));
              if c2_property x then c2_change y ~1 else ()))""")])


def merge_ors_flags(text):
    return replace_all("merge_ors_flags", text, [
        ("""    val touched_cs = join occ0 changed_cs;
    val touched_os = join oocc0 changed_os;""",
         """    val touched_cs = changed_cs;
    val touched_os = changed_os;"""),
        ("""    (*waiting: the parts that contain a touched parameter that was marked or is a root*)""",
         """    val _ =
      assigned |> List.app (fn xi =>
        (case deref_param tye xi of
          TVar (y, _) =>
            (if has lower xi then set_lower y else ();
             if has upper xi then set_upper y else ();
             restrict y (Vartab.lookup (! head_sets) xi))
        | _ => ()));
    (*waiting: the parts that contain a touched parameter that was marked or is a root*)""")])


def log_entry_by_entry(text):
    return replace_all("log_entry_by_entry", text, [
        ("  Added of int |", "  Added of int * typ Vartab.table |"),
        ("    #log m := Added id :: ! (#log m);", "    #log m := Added (id, #tye (! (#core m))) :: ! (#log m);"),
        ("      fold (fn Added id => Inttab.insert_set id | Removed",
         "      fold (fn Added (id, _) => Inttab.insert_set id | Removed"),
        ("""      (case (Type_Infer.deref tye lhs, Type_Infer.deref tye rhs) of
        (TVar (x, _), TVar (y, _)) =>
          (held := Inttab.update (id, (x, y)) (! held);""",
         """      (case
        let
          fun sides tye' = (Type_Infer.deref tye' lhs, Type_Infer.deref tye' rhs);
          val written =
            get_first (fn Added (id', tye') => if id' = id then SOME tye' else NONE | _ => NONE)
              log;
        in
          (case Option.map sides written of
            NONE => sides tye
          | SOME (Type _, Type _) => sides tye
          | SOME read => read)
        end
       of
        (TVar (x, _), TVar (y, _)) =>
          (held := Inttab.update (id, (x, y)) (! held);""")])


def sweep_changed_constraints_only(text):
    return replace_all("sweep_changed_constraints_only", text, [
        ("""          fold Vartab.insert_set (cstr_params (present cstrs removed id))) touched_cs
      |> Inttab.fold (fn (id, ()) =>
          fold Vartab.insert_set (roots_of (present obls resolved id))) changed_os
      |> fold (fn xi => fold (Vartab.insert_set o #1) (params_of env tye [TVar (xi, [])]))
          assigned
      |> fold (fold Vartab.insert_set o node_params env tye o #2) (added_nodes @ closed_nodes);""",
         """          fold Vartab.insert_set (cstr_params (present cstrs removed id))) touched_cs;""")])


SPECIAL = {"condition3_sorts_only": condition3_sorts_only,
           "counters_count_parameters": counters_count_parameters,
           "merge_ors_flags": merge_ors_flags, "log_entry_by_entry": log_entry_by_entry,
           "sweep_changed_constraints_only": sweep_changed_constraints_only}


# outcomes of tests that are not compared with a readings file
OTHER_OUTCOMES = ["counts_t14a.txt", "t14_check", "t11_r1"]

# mutants of the incremental solver, in the same form as MUTANTS
FAST_MUTANTS = [
    ("counters_count_parameters", "the counters count parameters, not constraints",
     "T14 (b): a text with parallel constraints", None, None),
    ("merge_ors_flags",
     "the log does not touch the constraints of an assigned parameter; a merge ORs the flags",
     "T14 (b) and (c), on_r (id (unbx (id (mkbx2 (id n0) (λv. on_r (id v))))))", None, None),
    ("merge_skips_order", "the constraints of a merged parameter do not enter the order again",
     "sqrt (fx (λu. g2 (fcx u) (unbx (id (cbx u))))) (E0 instead of u :: real)",
     "                    | _ => true);",
     "                    | _ =>\n"
     "                        not (Type_Infer.is_paramT T andalso Type_Infer.is_paramT other) orelse\n"
     "                        T = other);"),
    ("log_entry_by_entry",
     "the log is applied entry by entry: a constraint read with the substitution of its write",
     "T14 (b), f x ∧ gnb f ∧ P_real n0", None, None),
    ("sweep_changed_constraints_only", "after an event only the parts whose constraints changed are swept",
     "f n + k = r (E0 under the mutation)", None, None),
    ("no_waiting_fast", "the ready sets ignore waiting",
     "∀M∈Ms. M A = n",
     "        val free = not (Vartab.defined tye x) andalso not (has marks x);",
     "        val free = not (Vartab.defined tye x);"),
    ("head_set_ignores_head_above",
     "no head-set update when a parameter above gets a head",
     "y3 = m ∧ y3 = id t (T8 and T14 (b))",
     "      | (TVar (x, _), Type (a, _)) => (set_upper x; restrict x (SOME (heads_below env a)))",
     """      | (TVar (x, _), Type (a, _)) =>
          (set_upper x;
           if Inttab.defined changed_cs id then restrict x (SOME (heads_below env a)) else ())"""),
    ("counters_skip_added",
     "a constraint that a forced step adds after the first fixpoint does not update the counters",
     "T14 (b)",
     "           map_counter y (fn (c1, c2, c3) => (if has lower x then c1 + 1 else c1, c2, c3 + 1));",
     """           if Inttab.defined changed_cs id andalso not (Inttab.is_empty held0) then ()
           else map_counter y (fn (c1, c2, c3) => (if has lower x then c1 + 1 else c1, c2, c3 + 1));"""),
    ("head_set_skips_added",
     "a typed upper bound that a forced step adds after the first fixpoint does not update the head set",
     "T14 (b); the plan's text is still to be constructed",
     "      | (TVar (x, _), Type (a, _)) => (set_upper x; restrict x (SOME (heads_below env a)))",
     """      | (TVar (x, _), Type (a, _)) =>
          (set_upper x;
           if Inttab.defined changed_cs id andalso not (Inttab.is_empty held0) then ()
           else restrict x (SOME (heads_below env a)))"""),
    ("requeue_skips_lower", "?q <: ?y is not put back on the worklist when ?y is assigned",
     "T14 (b), example 1 (∀n::nat. sqrt n ≤ n - 1)",
     "                        not (if left then edge_out_of env a else edge_into env a)",
     "                        (if left then not (edge_out_of env a) else false)"),
    ("trial_skips_order", "no check against the order for a constraint added in a trial",
     "T14 (b); the plan's text is a random one of T12, which does not exist",
     "          NONE => enter_order env m id",
     "          NONE => if ! (#in_trial (#counts env)) > 0 then () else enter_order env m id"),
    ("trials_apply_log", "trials update the maintained data",
     "T14 (a), families 9 and 11",
     "   forced = forced_fast env};",
     "   forced = apply_log env o forced_fast env};"),
    ("requeue_all_after_head",
     "after a parameter gets a head, the worklist takes back all its constraints",
     "T14 (a), families 9 and 11",
     """                      Type (a, _) =>
                        not (Type_Infer.is_paramT other) orelse
                        not (if left then edge_out_of env a else edge_into env a)""",
     "                      Type _ => true"),
    ("selection_by_sweep", "every round computes the selection by a sweep",
     "T14 (a), families 3 and 4",
     "            (if by_sweep then sweep_selection env (reference_view (#fields fst2))",
     "            (if true then sweep_selection env (reference_view (#fields fst2))"),
    ("merge_wrong_direction", "a merge assigns the parameter that occurs in more constraints",
     "T14 (a), family 14 (constraints a merge enters into the order, updates of the occurrence "
     "index, constraints and obligations the worklist rule looks at)",
     "  unify_eq_by env (fn (xi, yi) => count_occ m xi <= count_occ m yi);",
     "  unify_eq_by env (fn (xi, yi) => count_occ m xi >= count_occ m yi);"),
    ("no_forward_cycle", "the forward step of the search of the order reports no cycle",
     "T14 (b), on_r (fxa (λu. u) (id n0)) ∧ on_r n0",
     "              if seen false x then Cycle (path true u @ path false x)",
     "              if false then Cycle (path true u @ path false x)"),
    ("no_backward_cycle", "the backward step of the search of the order reports no cycle",
     "T14 (b), on_r (fx (λu. fx (λw. g2 (anyp w) (if c then w else u)))) ∧ on_r n0",
     "              else if seen true y then Cycle (path true y @ path false z)",
     "              else if false then Cycle (path true y @ path false z)"),
    ("no_same_step_cycle",
     "a parameter that one step of the search reaches from both sides is no cycle (the paper's figure 7)",
     "T14 (b), on_r (fx (λu. id u)) ∧ on_r n0",
     "              else if x = y then Cycle (path true u @ [x] @ path false z)",
     "              else if false then Cycle (path true u @ [x] @ path false z)"),
    ("reorder_forward_only", "the reordering does not move the parameters visited backward",
     "T14 (b), feed (un_vbox (id (mk_vbox n0))) (λz. feed (un_vbox (id (mk_vbox z))) (λz. …))",
     "    val above = if t = v then [] else group (fn i => i > rank t) backward;",
     "    val above = (backward; []: indexname list);"),
    ("selection_sweeps_parts", "every round reads the parts from a sweep of the constraints",
     "T14 (a), family 12 (constraints and parameters read by a sweep of G)",
     "          part = fn x => part_of (#2 (Lazy.force swept)) x}",
     "          part = part_of (#2 (Lazy.force swept))}"),
    ("ends_take_middle", "a new first or last element of the order takes the middle of the gap",
     "T14 (a), family 12 (labels of the order written)",
     "      if (x = order_base) = (x' = order_base) orelse gap x' <= 2 * order_step then gap x' div 2",
     "      if true then gap x' div 2"),
    ("fast_condition1_first_bound", "C1 reads only the first direct typed lower bound",
     "T14 (b), (n::nat) = (i::int)",
     "                let val ls = map (head_of tye) (lows x)",
     "                let val ls = [head_of tye (hd (lows x))]"),
    ("fast_region_direct_only", "the region walk of condition 3 stops at the direct neighbours",
     "T14 (b), id w = c ∧ on_other w with t2s",
     "                    union (op =) (pairs y)",
     "                    I"),
    ("fast_sorts_ignored", "a round reads every selected parameter with the empty sort",
     "T14 (b), (x1::real) = 2 ∧ x1 ≤ card A",
     "    fun sort_of x = the_default [] (Vartab.lookup sorts x);",
     "    fun sort_of _ = [];"),
    ("unlink_keeps_prev", "unlink leaves the successor's predecessor at the removed element",
     "T14 (b), ∀n::nat. sqrt n ≤ n - 1",
     "        #prevs m := (! (#prevs m) |> Vartab.delete x |> Vartab.update (n, p));",
     "        #prevs m := Vartab.delete x (! (#prevs m));"),
    ("sweep_all_marked", "every application of the log sweeps every marked part",
     "T14 (a), family 15",
     "        if Vartab.defined marks0 p orelse is_root p then sweep p else ()) touched_params ();",
     "        if Vartab.defined marks0 p orelse is_root p then sweep p else ())\n"
     "          (Vartab.merge (K true) (touched_params, marks0)) ();"),
    ('fast_node_examination_log_not_applied', 'the log is not applied after the answers of an examination',
     'T14 (b), on_real (dot_px (dot_pq q))',
     '          SOME (true, fst3) => rounds n chosen fst3',
     '          SOME (true, fst3) => rounds n chosen (drop_log fst3)'),
    ('fast_node_final_round_log_not_applied', 'the log is not applied after a final round',
     'T14 (b), filter (λH. dot_parent H ≠ H) Hg',
     '                (SOME {final_round, ...}, _ :: _) => rounds n chosen (final_round fst2)',
     '                (SOME {final_round, ...}, _ :: _) => rounds n chosen (drop_log (final_round fst2))'),
    ('fast_node_refine_not_swept', 'waiting is not computed again after a Refine',
     'T14 (b), ?vone = Gn ∧ sqrt k0 = 0',
     '    on_core env m [#headT (node_entry (! (#core m)) i)] (refine_node env i U)),',
     '    (on_core env m [#headT (node_entry (! (#core m)) i)] (refine_node env i U);\n     #log m := filter_out (fn Assigned _ => true | _ => false) (! (#log m)))),'),
    ('fast_node_touched_misses_assigned', 'the nodes of an assigned parameter are not looked at again',
     'T11, the counts of sqrt (?vpick b) = r',
     '      |> fold (nodes_of nocc0) assigned\n',
     ''),
    ('fast_node_touched_misses_marked', 'a marked node is not looked at again',
     'T11, the counts of tsel0 (str (dot_px p) n) r = r',
     '      |> fold marked closed_nodes\n',
     ''),
    ('fast_node_touched_misses_touched_params', 'the nodes of a touched parameter that is not assigned are not looked at again',
     'T11, at_mon H w ∧ prd (dot_f H) ∧ sqrt k0 = 0 (T14 (b): the node is not examined at the '
     'fixpoint after the first round; under plain fast 2 solves and 1 final round instead of 1 and 0)',
     '\n      |> Vartab.fold (nodes_of (! nocc) o #1) touched_params;',
     ';'),
    ('fast_node_index_not_moved', 'the index of the nodes of a parameter does not move with an assignment',
     'T14 (b), on_real (dot_px (dot_pq q))',
     '      assigned |> List.app (fn xi =>\n        (case Vartab.lookup (! nocc) xi of',
     '      [] |> List.app (fn xi =>\n        (case Vartab.lookup (! nocc) xi of'),
    ('fast_node_closed_stay_indexed', 'a decided node stays in the index of the nodes of a parameter',
     'T14 (b), filter (λH. dot_parent H ≠ H) Hg',
     '      closed_nodes |> List.app (fn (i, entry) =>',
     '      [] |> List.app (fn (i, entry) =>'),
    ('fast_node_roots_not_waiting', 'the maintained waiting marks ignore the parameters only in the result of an undecided node',
     'T11, (λt. ldot_xpos t) (mk k) + r',
     '         | NONE => false))) (occurrences oocc p) orelse\n',
     '         | NONE => false))) (occurrences oocc p) orelse false andalso\n'),
    ('fast_node_decide_not_noted', 'the assignments of the application of a decision are not noted',
     'T14 (b), on_real (dot_px p)',
     '      on_core env m (result :: argTs @ fold_types cons t []) (decide_node env i t)',
     '      on_core env m [] (decide_node env i t)'),
]


# the defaults of the configs of the solver (coercion_prototype_solver, coercion_prototype_check)
DEFAULTS = ("\\<^binding>\\<open>coercion_prototype_solver\\<close> (K \"reference\")",
            "\\<^binding>\\<open>coercion_prototype_check\\<close> (K \"none\")")

# the defaults of the configs of the solver "auto": name, default
BOUNDS = {"small": 64, "sweeps": 4, "sweeps0": 128}

# (name, what the variant is, solver, check, the bounds of "auto" that differ)
VARIANTS = [
    ("fast", "the incremental solver", "fast", "none", {}),
    ("fast_check", "the incremental solver, checked against a sweep at every fixpoint (T14 (b))",
     "fast", "against_sweep", {}),
    ("rounds_by_sweep",
     "the incremental solver's forced steps, every round by the reference's sweep (T14 (c))",
     "fast", "rounds_by_sweep", {}),
    ("auto", "sweeps on a small batch within their bound, then the incremental solver",
     "auto", "none", {}),
    ("auto_takes_over",
     "sweeps on every batch until they have read 24 constraints or parameters, then the "
     "incremental solver, checked against a sweep at every fixpoint",
     "auto", "against_sweep", {"small": 1000000, "sweeps": 0, "sweeps0": 24}),
]

FAST_VARIANT = "fast_check"


def with_defaults(text, solver, check, bounds={}):
    solver_old, check_old = DEFAULTS
    assert text.count(solver_old) == 1 and text.count(check_old) == 1, "the defaults"
    text = text.replace(solver_old, solver_old.replace('"reference"', f'"{solver}"')) \
               .replace(check_old, check_old.replace('"none"', f'"{check}"'))
    for name, value in bounds.items():
        old = f"\\<^binding>\\<open>coercion_prototype_{name}\\<close> (K {BOUNDS[name]})"
        assert text.count(old) == 1, f"the default of {name}"
        text = text.replace(old, old.replace(f"(K {BOUNDS[name]})", f"(K {value})"))
    return text


def mutate(name, old, new, text):
    if old is None:
        return SPECIAL[name](text)
    if old == "":
        return text
    assert text.count(old) == 1, f"{name}: the text to replace occurs {text.count(old)} times"
    return text.replace(old, new)


def copies():
    """(directory, theory prefix, kind, name, what, the plan's text, source)"""
    source = (HERE / SOURCE).read_text(encoding="utf-8")
    result = []
    for k, (name, what, text, old, new) in enumerate(MUTANTS):
        kind = "control" if name == "control" else "mutant"
        result.append((f"m{k:02d}_{name}", f"M{k:02d}_", kind, name, what, text,
                       mutate(name, old, new, source)))
    for k, (name, what, solver, check, bounds) in enumerate(VARIANTS, 1):
        result.append((f"v{k}_{name}", f"V{k}_", "variant", name, what, "every test passes",
                       with_defaults(source, solver, check, bounds)))
    _, _, solver, check, _ = next(v for v in VARIANTS if v[0] == FAST_VARIANT)
    for k, (name, what, text, old, new) in enumerate(FAST_MUTANTS, 1):
        result.append((f"f{k:02d}_{name}", f"F{k:02d}_", "mutant", name, what, text,
                       with_defaults(mutate(name, old, new, source), solver, check)))
    return result


def rename(text, prefix):
    """prefix the theory names in the header (the part before `begin`)"""
    head, sep, rest = text.partition("\nbegin")
    head = re.sub(r"\bCoercion_Prototype", prefix + "Coercion_Prototype", head)
    # a copy lies elsewhere: no checked references to files outside it
    rest = rest.replace("\\<^file>", "")
    return head + sep + rest


def make(out, names):
    out.mkdir(parents=True, exist_ok=True)
    imports = {group: [] for group in TESTS}
    made = 0
    for d_name, prefix, _, name, what, text, source in copies():
        if names and name not in names and d_name not in names:
            continue
        made += 1
        d = out / d_name
        if d.exists():
            shutil.rmtree(d)
        d.mkdir()
        for f in HERE.iterdir():
            if f.suffix == ".thy" and f.stem.startswith("Coercion_Prototype"):
                text_ = rename(f.read_text(encoding="utf-8"), prefix)
                if LOAD in text_:
                    text_ = text_.replace(LOAD, LOAD + "\ndeclare [[coercion_prototype_outcomes]]\n")
                (d / (prefix + f.name)).write_text(text_, encoding="utf-8")
            elif f.suffix == ".ML" or (f.suffix == ".txt" and f.name.startswith("readings")):
                shutil.copy(f, d / f.name)
        (d / SOURCE).write_text(source, encoding="utf-8")
        for group, theories in TESTS.items():
            tests = " ".join(prefix + t for t in theories)
            (d / f"{prefix}All_{group}.thy").write_text(
                f"theory {prefix}All_{group}\n  imports {tests}\nbegin\n\n"
                f"text \\<open>{what}; to be caught by: {text}\\<close>\n\nend\n", encoding="utf-8")
            imports[group].append(f'"{d.name}/{prefix}All_{group}"')
    for group in TESTS:
        (out / f"Mutants_{group}.thy").write_text(
            f"theory Mutants_{group}\n  imports\n    " + "\n    ".join(imports[group]) +
            "\nbegin\n\nend\n", encoding="utf-8")
    print(f"{made} copies in {out}")


def report(out):
    """a test of a copy fails when its outcome is not that of the control (where the control has one;
    the control's own failures are listed with it)"""
    expected = sorted([f.name for f in HERE.glob("readings*.txt")] + OTHER_OUTCOMES)
    tally = {"caught": 0, "SURVIVED": 0, "DID NOT RUN": 0}
    control_dir = out / f"m00_{MUTANTS[0][0]}"
    control = {f: (control_dir / (f + ".outcome")).read_text(encoding="utf-8")
               for f in expected if (control_dir / (f + ".outcome")).exists()}
    for d_name, _, kind, name, what, text, _ in copies():
        d = out / d_name
        if not d.exists():
            continue
        outcome = {f: (d / (f + ".outcome")) for f in expected}
        ran = [f for f in expected if outcome[f].exists()]

        def fails(f):
            result = outcome[f].read_text(encoding="utf-8")
            if kind == "control" or f not in control:
                return result.startswith("failed")
            return result != control[f]
        failed = [f for f in ran if fails(f)]
        missing = len(expected) - len(ran)
        if kind != "mutant":
            state = "passes" if not failed and not missing else "FAILS"
        elif failed:
            state = "caught"
        elif missing:
            state = "DID NOT RUN"
        else:
            state = "SURVIVED"
        tally[state] = tally.get(state, 0) + 1
        note = f" ({missing} of {len(expected)} tests wrote no outcome)" if missing else ""
        def first_failure(f):
            lines = outcome[f].read_text(encoding="utf-8").splitlines()[1:]
            shown = [line.strip() for line in lines
                     if not line.startswith("The readings differ")
                     and not line.strip().startswith(("recorded:", "now:"))]
            return f"{f}: " + " | ".join(shown)[:160]
        if state in ("passes", "caught") and not note:
            by = f"; by {first_failure(failed[0])}" if state == "caught" else ""
            print(f"{d_name}: {state}{by}")
        else:
            print(f"{d_name}: {state}{note}")
            print(f"      {what}; the plan's text: {text}")
            for f in failed:
                print(f"      {first_failure(f)}")
    print(", ".join(f"{n} {s}" for s, n in tally.items() if n))


def check():
    source = (HERE / SOURCE).read_text(encoding="utf-8")
    n = 0
    for _, _, kind, name, _, _, mutated in copies():
        if kind == "mutant":
            assert mutated != with_defaults(source, *next(
                (v[2], v[3]) for v in VARIANTS if v[0] == FAST_VARIANT)) and mutated != source, name
            n += 1
    print(f"{n} mutations and {len(VARIANTS)} variants apply")


if __name__ == "__main__":
    if sys.argv[1:] == ["check"]:
        check()
    elif len(sys.argv) >= 3 and sys.argv[1] == "make":
        make(Path(sys.argv[2]).resolve(), sys.argv[3:])
    elif len(sys.argv) == 3 and sys.argv[1] == "report":
        report(Path(sys.argv[2]).resolve())
    else:
        sys.exit(__doc__)
