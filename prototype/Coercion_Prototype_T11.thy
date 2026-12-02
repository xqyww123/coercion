theory Coercion_Prototype_T11
  imports Coercion_Prototype_Test
begin

text \<open>T11 of the plan (13.5): deferred nodes, with stand-in kinds (\<^file>\<open>t11_kinds.ML\<close>).
  The texts are written with stand-in constants:
  \<^item> \<open>dot_f x\<close> stands for the field access \<open>x.f\<close> of dot_syntax (kind \<open>field\<close>, decided by the
    head of the type of its argument); \<open>ldot_f x\<close> for the same field when the object's type is
    only known after stage 0 (kind \<open>learn\<close>, the D14 form, with a learning run).
  \<^item> \<open>vmul x y\<close> and \<open>vadd x y\<close> stand for concept's notations \<open>x * y\<close> and \<open>x + y\<close>: a check at
    stage -200 (as concept's step) makes each occurrence a placeholder \<open>Var\<close> of type
    \<open>?t \<Rightarrow> ?t \<Rightarrow> ?t\<close> (kind \<open>var\<close>, with \<open>Refine\<close> and \<open>Choose\<close>); \<open>?vpick\<close> and \<open>?vone\<close>, written as
    schematic variables, are placeholders of type \<open>?a\<close>.
  \<^item> \<open>tsel s x\<close>, \<open>tsel0 s x\<close> and \<open>tsel1 s x\<close> are decided by the term of their first argument
    \<open>s\<close> (kind \<open>term\<close>).
  \<^item> \<open>pdot pl x\<close> stands for \<open>x.px\<close> written with dot_syntax's carrier and its payload \<open>pl\<close>
    (kind \<open>payload\<close>).\<close>

typedecl pt
typedecl pt2
typedecl point
typedecl 'a yt
typedecl sx

consts
  px :: "pt \<Rightarrow> nat"
  pq :: "pt2 \<Rightarrow> pt"
  ih :: "int list \<Rightarrow> int"
  mem :: "'a list \<Rightarrow> 'a \<Rightarrow> bool"
  parent :: "'a grp \<Rightarrow> 'a mon"
  gcarrier :: "'a grp \<Rightarrow> 'a set"
  subs :: "'a grp \<Rightarrow> 'a mon set"
  gf :: "'a grp \<Rightarrow> 'a set"
  mf :: "'a mon \<Rightarrow> bool"
  yg :: "'a yt \<Rightarrow> 'a grp"
  xpos :: "point \<Rightarrow> int"
  pval :: "point \<Rightarrow> real"
  mkP :: "int \<Rightarrow> point"
  mk :: "'a \<Rightarrow> 'b"
  dot_px :: "'a \<Rightarrow> 'b"
  dot_pq :: "'a \<Rightarrow> 'b"
  dot_ih :: "'a \<Rightarrow> 'b"
  dot_mem :: "'a \<Rightarrow> 'b"
  dot_parent :: "'a \<Rightarrow> 'b"
  dot_carrier :: "'a \<Rightarrow> 'b"
  dot_subs :: "'a \<Rightarrow> 'b"
  dot_f :: "'a \<Rightarrow> 'b"
  dot_g :: "'a \<Rightarrow> 'b"
  ldot_xpos :: "'a \<Rightarrow> 'b"
  ldot_val :: "'a \<Rightarrow> 'b"
  vmul :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"
  vadd :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"
  gmul :: "'a grp \<Rightarrow> 'a grp \<Rightarrow> 'a grp"
  gadd :: "'a grp \<Rightarrow> 'a grp \<Rightarrow> 'a grp"
  rmul :: "'a rng \<Rightarrow> 'a rng \<Rightarrow> 'a rng"
  radd :: "'a rng \<Rightarrow> 'a rng \<Rightarrow> 'a rng"
  msub :: "'a mon \<Rightarrow> 'a mon \<Rightarrow> 'a mon"
  pb :: "bool \<Rightarrow> nat"
  pn :: "nat \<Rightarrow> nat"
  one_ng :: "nat grp"
  one_ig :: "int grp"
  tsel :: "'s \<Rightarrow> 'a \<Rightarrow> 'b"
  tsel0 :: "sx \<Rightarrow> real \<Rightarrow> real"
  str :: "nat \<Rightarrow> real \<Rightarrow> sx"
  str2 :: "'a \<Rightarrow> sx"
  sop :: "sx \<Rightarrow> real \<Rightarrow> real"
  sop_g :: "sx \<Rightarrow> real \<Rightarrow> real"
  sop_d :: "sx \<Rightarrow> real \<Rightarrow> real"
  prd :: "'a \<Rightarrow> bool"
  is_mon :: "'a mon \<Rightarrow> bool"
  on_real :: "real \<Rightarrow> bool"
  at_mon :: "'a grp \<Rightarrow> 'a mon \<Rightarrow> bool"
  bsel :: "'a \<Rightarrow> bool"
  tsel1 :: "sx \<Rightarrow> nat set \<Rightarrow> real"
  str3 :: "nat \<Rightarrow> sx"
  sop1 :: "sx \<Rightarrow> nat set \<Rightarrow> real"
  sop2 :: "sx \<Rightarrow> real \<Rightarrow> real"
  pdot :: "'n \<Rightarrow> 'a \<Rightarrow> 'b"

adhoc_overloading mk \<rightleftharpoons> mkP

text \<open>\<open>at_mon G m\<close>: the type of \<open>G\<close> is an equation, \<open>m\<close> stands where a monoid of the same
  type argument is expected.\<close>

declare [[xcoercion_args at_mon -]]

text \<open>A node under \<open>bsel\<close> is in a position that forbids coercions.\<close>

declare [[xcoercion_args bsel -]]

text \<open>A carrier of a field access forbids a coercion on its object (11.8).\<close>

declare [[xcoercion_args dot_px -]] [[xcoercion_args dot_pq -]] [[xcoercion_args dot_ih -]]
  [[xcoercion_args dot_mem -]] [[xcoercion_args dot_parent -]] [[xcoercion_args dot_carrier -]]
  [[xcoercion_args dot_subs -]] [[xcoercion_args dot_f -]] [[xcoercion_args dot_g -]]
  [[xcoercion_args ldot_xpos -]] [[xcoercion_args ldot_val -]]

text \<open>The carrier of dot_syntax with its payload (11.8): the payload and the object are equations.\<close>

declare [[xcoercion_args pdot - -]]

ML_file \<open>t11_kinds.ML\<close>

ML \<open>
structure T11_Setup =
struct

val const = T11_Kinds.const;

val fields =
 [("px", const \<^const_name>\<open>px\<close>), ("pq", const \<^const_name>\<open>pq\<close>),
  ("ih", const \<^const_name>\<open>ih\<close>), ("mem", const \<^const_name>\<open>mem\<close>),
  ("parent", const \<^const_name>\<open>parent\<close>), ("carrier", const \<^const_name>\<open>gcarrier\<close>),
  ("subs", const \<^const_name>\<open>subs\<close>), ("f", const \<^const_name>\<open>gf\<close>),
  ("f", const \<^const_name>\<open>mf\<close>), ("g", const \<^const_name>\<open>yg\<close>),
  ("xpos", const \<^const_name>\<open>xpos\<close>), ("val", const \<^const_name>\<open>pval\<close>)];

val field_heads =
 [(\<^const_name>\<open>dot_px\<close>, "px"), (\<^const_name>\<open>dot_pq\<close>, "pq"),
  (\<^const_name>\<open>dot_ih\<close>, "ih"), (\<^const_name>\<open>dot_mem\<close>, "mem"),
  (\<^const_name>\<open>dot_parent\<close>, "parent"), (\<^const_name>\<open>dot_carrier\<close>, "carrier"),
  (\<^const_name>\<open>dot_subs\<close>, "subs"), (\<^const_name>\<open>dot_f\<close>, "f"),
  (\<^const_name>\<open>dot_g\<close>, "g")];

val learn_heads = [(\<^const_name>\<open>ldot_xpos\<close>, "xpos"), (\<^const_name>\<open>ldot_val\<close>, "val")];

(*the candidate that swaps the arguments: x * y is msub y x*)
val swapped =
  let
    val msub = const \<^const_name>\<open>msub\<close>;
    val T = domain_type (fastype_of msub);
  in Abs ("a", T, Abs ("b", T, msub $ Bound 0 $ Bound 1)) end;

val var_table =
 [("vmul",
    [const \<^const_name>\<open>gmul\<close>, const \<^const_name>\<open>rmul\<close>, const \<^const_name>\<open>times\<close>, swapped]),
  ("vadd", [const \<^const_name>\<open>radd\<close>, const \<^const_name>\<open>gadd\<close>, const \<^const_name>\<open>plus\<close>]),
  ("vpick", [const \<^const_name>\<open>pb\<close>, const \<^const_name>\<open>pn\<close>]),
  ("vone", [const \<^const_name>\<open>one_ng\<close>, const \<^const_name>\<open>one_ig\<close>])];

val placeholder_names = [(\<^const_name>\<open>vmul\<close>, "vmul"), (\<^const_name>\<open>vadd\<close>, "vadd")];

(*the keys of the term kind, compared without types*)
val term_keys =
  let fun free x = Free (x, dummyT) in
   [(const \<^const_name>\<open>str\<close> $ (const \<^const_name>\<open>px\<close> $ free "p") $ free "n",
      const \<^const_name>\<open>sop\<close>),
    (const \<^const_name>\<open>str2\<close> $ (const \<^const_name>\<open>gmul\<close> $ free "a1" $ free "b1"),
      const \<^const_name>\<open>sop_g\<close>),
    (const \<^const_name>\<open>str3\<close> $ (const \<^const_name>\<open>px\<close> $ free "p"),
      const \<^const_name>\<open>sop1\<close>),
    (const \<^const_name>\<open>str2\<close> $
      (const \<^const_name>\<open>sop1\<close> $ (const \<^const_name>\<open>str3\<close> $ (const \<^const_name>\<open>px\<close> $ free "p")) $
        (const \<^const_name>\<open>gf\<close> $ free "H")),
      const \<^const_name>\<open>sop2\<close>)]
  end;

val _ =
  Theory.setup (Context.theory_map
   (Node_Kinds.add_node_kind "field"
      (T11_Kinds.field_kind "field" T11_Kinds.field_active false field_heads fields) #>
    Node_Kinds.add_node_kind "learn"
      (T11_Kinds.field_kind "learn" T11_Kinds.learn_active true learn_heads fields) #>
    Node_Kinds.add_node_kind "var" (T11_Kinds.var_kind var_table) #>
    Node_Kinds.add_node_kind "term"
      (T11_Kinds.term_kind [\<^const_name>\<open>tsel\<close>, \<^const_name>\<open>tsel0\<close>, \<^const_name>\<open>tsel1\<close>]
        term_keys (const \<^const_name>\<open>sop_d\<close>)) #>
    Node_Kinds.add_node_kind "payload" (T11_Kinds.payload_kind \<^const_name>\<open>pdot\<close> fields "px") #>
    Syntax_Phases.term_check' ~200 "t11_placeholders" (T11_Kinds.placeholders placeholder_names)));

(*the batch of a text as the check at stage -101 sees it*)
fun batch ctxt src =
  let
    val t = Syntax.parse_term ctxt (Syntax.implode_input src);
    val t' = (case T11_Kinds.placeholders placeholder_names [t] ctxt of SOME ([u], _) => u | _ => t);
    val (_, raw) = Proof_Context.prepare_sorts ctxt [t'];
    val (ts, ps) = Type_Infer_Context.prepare_positions ctxt raw;
  in (ts, ts @ map (Logic.mk_type o snd) ps) end;

(*R1 (11.8): the reading of the text is the reading of its E(C), with every node written out*)
fun r1 ctxt srcs =
  let
    val ctxt' = Config.put Coercion_Prototype.enabled true ctxt;
    fun failure src =
      let val (ts, b) = batch ctxt' src in
        (case Exn.result (fn () => hd (Coercion_Prototype.infer ctxt' b)) () of
          Exn.Res t =>
            let
              val ec = take (length ts) (Coercion_Prototype.explicit ctxt' b);
              fun differs reading =
                SOME (Input.string_of src ^ ": " ^ Syntax.string_of_term ctxt' t ^ " but E(C) " ^
                  Syntax.string_of_term ctxt' (hd ec) ^ " " ^ reading);
            in
              (*a text that reads while its E(C) is an error fails R1 too*)
              (case Exn.result (fn () => hd (Coercion_Prototype.infer ctxt' ec)) () of
                Exn.Res u =>
                  if t aconv u then NONE else differs ("reads " ^ Syntax.string_of_term ctxt' u)
              | Exn.Exn exn => differs ("is an error: " ^ Runtime.exn_message exn))
            end
        | Exn.Exn _ => NONE)
      end;
  in Prototype_Readings.conclude ctxt "t11_r1" (map_filter failure srcs) end;

fun result ctxt (Exn.Res t) = Prototype_Readings.show ctxt t
  | result _ (Exn.Exn (ERROR msg)) = "ERROR " ^ hd (split_lines msg)
  | result _ (Exn.Exn exn) = "EXCEPTION " ^ Runtime.exn_message exn;

fun read ctxt src = Exn.result (fn () => Syntax.read_term ctxt (Syntax.implode_input src)) ();

(*the solver's counts on the batch of a text (of the attempt when it reads the text), recorded for
  the reference version; the solver of the context counts the same, and so does the solver "auto"
  wherever its incremental solver takes over (T14 (d)), but for the parameters visited for
  condition 3, which the two versions count differently (13.3)*)
fun counts ctxt srcs =
  let
    val ctxt' = Config.put Coercion_Prototype.enabled true ctxt;
    val reference = Config.put Coercion_Prototype.solver "reference" ctxt';
    fun get ctxt'' src = Coercion_Prototype.infer_counts ctxt'' (#2 (batch ctxt'' src));
    fun show cs = "  " ^ commas (map (fn (name, n) => string_of_int n ^ " " ^ name) cs);
    val shared = filter_out (equal "parameters visited for condition 3" o #1);
    val solvers =
      ("the solver of the context", ctxt') ::
        map (fn k =>
            ("the solver \"auto\" taking over after " ^ string_of_int k ^ " reads",
              Prototype_Readings.auto_takes_over k ctxt'))
          Prototype_Readings.takeover_bounds;
    fun differs src =
      let val cs = get reference src in
        solvers |> get_first (fn (name, ctxt'') =>
          let val cs' = get ctxt'' src in
            if shared cs = shared cs' then NONE
            else SOME (Input.string_of src ^ ": " ^ name ^ " counts" ^ show cs')
          end)
      end;
    val name = "readings_t11_counts.txt";
  in
    (case map_filter differs srcs of
      [] =>
        Prototype_Readings.check_lines ctxt name
          (maps (fn src => [Input.string_of src, show (get reference src)]) srcs)
    | failures => Prototype_Readings.conclude ctxt name failures)
  end;

(*the learning runs of one reading, and the calls of the var kind inside them*)
fun learning ctxt name srcs =
  let
    val ctxt' = Config.put Coercion_Prototype.enabled true ctxt;
    fun line src =
      let
        val counts as {learning_runs, examined_in_learning, ...} = T11_Kinds.new_counts ();
        val r = read (T11_Kinds.Counts.put (SOME counts) ctxt') src;
      in
        [Input.string_of src, "  " ^ result ctxt r,
         "  " ^ string_of_int (! learning_runs) ^ " learning runs, " ^
          string_of_int (! examined_in_learning) ^ " calls of the var kind in learning runs"]
      end;
  in Prototype_Readings.check_lines ctxt name (maps line srcs) end;

(*texts that depend on the strategy of the var kind: each strategy, with the coercions on and off*)
fun strategies ctxt srcs =
  let
    fun rd strategy on =
      read (ctxt |> Config.put T11_Kinds.strategy strategy
        |> Config.put Coercion_Prototype.enabled true |> Config.put Subtyping.coercion_enabled on);
    fun lines src =
      ["one", "all"] |> maps (fn s =>
        [Input.string_of src ^ "   (strategy " ^ s ^ ")",
         "  on:  " ^ result ctxt (rd s true src), "  off: " ^ result ctxt (rd s false src)]);
  in Prototype_Readings.check_lines ctxt "readings_t11_choose.txt" (maps lines srcs) end;

end;
\<close>

context
  fixes p :: pt and q :: pt2 and r r2 :: real and ns xs :: "nat list" and n k0 :: nat
    and b :: bool and G K :: "'a grp" and M :: "'a mon" and R :: "'a rng" and y :: "'a yt"
    and Hs :: "real grp list" and Hg :: "'a grp list" and p0 q0 :: nat and ps :: "pt list"
    and rs :: "real list" and Gn :: "nat grp" and i :: int and fs :: "(nat \<Rightarrow> real) list"
begin

text \<open>The readings, with stock's (a node under stock's inference is the kind's error, 11.7) and
  the properties of the prototype's tests (P2 among them: a text that needs no coercion is read
  the same with the coercions off, at stage -1, as on).\<close>

ML_val \<open>
Prototype_Readings.compare_all \<^context> "readings_t11.txt"
 [\<open>on_real (dot_px p)\<close>,
  \<open>on_real (dot_px (dot_pq q))\<close>,
  \<open>(\<lambda>t. ldot_xpos t) (mk k) + r\<close>,
  \<open>(\<lambda>t. ldot_xpos t) (mk k) < sqrt 2\<close>,
  \<open>(\<lambda>t. dot_ih t) ns\<close>,
  \<open>dot_mem xs r\<close>,
  \<open>sqrt (?vpick b) = r\<close>,
  \<open>prd (dot_f x) \<and> x = dot_g y \<and> is_mon x\<close>,
  \<open>vmul n r\<close>,
  \<open>vmul M G\<close>,
  \<open>filter (\<lambda>H. dot_parent H \<noteq> H) Hg\<close>,
  \<open>map (\<lambda>p. dot_px p) ps = rs\<close>,
  \<open>filter (\<lambda>H. p0 \<in> dot_carrier H \<and> p0 = q0) Hs\<close>,
  \<open>filter (\<lambda>H. K \<in> dot_subs H \<and> K = G) Hg\<close>,
  \<open>vmul ((\<lambda>t. ldot_val t) (mk k)) y1\<close>,
  \<open>vmul ((\<lambda>t. ldot_val t) (mk k)) y1 = r \<and> sqrt n = 0\<close>,
  \<open>on_real ((\<lambda>t. ldot_xpos t) (mk k) + r) \<and> on_real ((\<lambda>t. ldot_xpos t) (mk j) + r2)\<close>,
  \<open>y1 = ?vpick x1 \<and> y1 = G \<and> y1 = R\<close>,
  \<open>tsel (str (dot_px p) n) r = r\<close>,
  \<open>tsel0 (str (dot_px p) n) r = r\<close>,
  \<open>tsel (str2 (vmul a1 b1)) r = r \<and> sqrt k0 = 0\<close>,
  \<open>?vone = Gn \<and> sqrt k0 = 0\<close>,
  \<open>dot_px p = n\<close>,
  \<open>(\<lambda>t. ldot_xpos t) (mk k) = i\<close>,
  \<open>vmul G K = G\<close>,
  \<open>at_mon H w \<and> prd (dot_f H) \<and> sqrt k0 = 0\<close>,
  \<open>dot_mem fs (\<lambda>n::nat. n)\<close>,
  \<open>bsel (dot_mem xs r)\<close>,
  \<open>prd (dot_f (if b then G else M))\<close>,
  \<open>tsel0 (str2 (tsel1 (str3 (px p)) (dot_f H))) r = r \<and> at_mon H w \<and> sqrt k0 = 0\<close>,
  \<open>on_real (pdot pl p)\<close>]
\<close>

text \<open>R1 (11.8): every text above that has a reading is read as its E(C), every node written
  out, is read (\<open>aconv\<close>).\<close>

ML_val \<open>
T11_Setup.r1 \<^context>
 [\<open>on_real (dot_px p)\<close>,
  \<open>on_real (dot_px (dot_pq q))\<close>,
  \<open>(\<lambda>t. ldot_xpos t) (mk k) + r\<close>,
  \<open>(\<lambda>t. ldot_xpos t) (mk k) < sqrt 2\<close>,
  \<open>dot_mem xs r\<close>,
  \<open>sqrt (?vpick b) = r\<close>,
  \<open>prd (dot_f x) \<and> x = dot_g y \<and> is_mon x\<close>,
  \<open>vmul n r\<close>,
  \<open>vmul M G\<close>,
  \<open>filter (\<lambda>H. dot_parent H \<noteq> H) Hg\<close>,
  \<open>map (\<lambda>p. dot_px p) ps = rs\<close>,
  \<open>filter (\<lambda>H. p0 \<in> dot_carrier H \<and> p0 = q0) Hs\<close>,
  \<open>filter (\<lambda>H. K \<in> dot_subs H \<and> K = G) Hg\<close>,
  \<open>vmul ((\<lambda>t. ldot_val t) (mk k)) y1\<close>,
  \<open>vmul ((\<lambda>t. ldot_val t) (mk k)) y1 = r \<and> sqrt n = 0\<close>,
  \<open>on_real ((\<lambda>t. ldot_xpos t) (mk k) + r) \<and> on_real ((\<lambda>t. ldot_xpos t) (mk j) + r2)\<close>,
  \<open>tsel (str (dot_px p) n) r = r\<close>,
  \<open>tsel0 (str (dot_px p) n) r = r\<close>,
  \<open>?vone = Gn \<and> sqrt k0 = 0\<close>,
  \<open>dot_px p = n\<close>,
  \<open>(\<lambda>t. ldot_xpos t) (mk k) = i\<close>,
  \<open>vmul G K = G\<close>,
  \<open>dot_mem fs (\<lambda>n::nat. n)\<close>,
  \<open>prd (dot_f (if b then G else M))\<close>,
  \<open>tsel0 (str2 (tsel1 (str3 (px p)) (dot_f H))) r = r \<and> at_mon H w \<and> sqrt k0 = 0\<close>,
  \<open>on_real (pdot pl p)\<close>]
\<close>

text \<open>The solves: one, and a copy solved for each final round.  \<open>tsel0\<close> has a type without
  parameters: the inner node is decided at the first fixpoint and marks it, so it is decided at the
  next one, without a final round.  \<open>?vpick\<close> is decided once the forced steps give its argument a
  type.  The object of \<open>H.parent\<close> is in the part of its result, which waits: a final round.
  In \<open>at_mon H w \<and> prd (dot_f H) \<and> sqrt k0 = 0\<close> the object of \<open>H.f\<close> has the type
  \<open>?a grp\<close>, and \<open>?a\<close> is in one constraint, \<open>?w <: ?a mon\<close>.  The first round (C2) gives \<open>w\<close>
  the head \<open>mon\<close>, and the forced steps remove the constraint without assigning \<open>?a\<close>: the node
  is examined at the next fixpoint, and decided there.  In the \<open>tsel1\<close> text the same happens to
  \<open>H.f\<close> after \<open>tsel1\<close> was decided and \<open>tsel0\<close> examined again: the decision of \<open>H.f\<close> marks
  \<open>tsel0\<close> past the decided \<open>tsel1\<close> (11.4).  The attempt reads \<open>(\<lambda>t. dot_px t) p = n\<close>: the
  node waits on the type of \<open>t\<close> and is examined again when it is bound (11.3), without a final
  round.  The payload of \<open>pdot\<close> is an equation: no final round.\<close>

ML_val \<open>
T11_Setup.counts \<^context>
 [\<open>on_real (dot_px p)\<close>,
  \<open>on_real (dot_px (dot_pq q))\<close>,
  \<open>sqrt (?vpick b) = r\<close>,
  \<open>filter (\<lambda>H. dot_parent H \<noteq> H) Hg\<close>,
  \<open>map (\<lambda>p. dot_px p) ps = rs\<close>,
  \<open>filter (\<lambda>H. p0 \<in> dot_carrier H \<and> p0 = q0) Hs\<close>,
  \<open>filter (\<lambda>H. K \<in> dot_subs H \<and> K = G) Hg\<close>,
  \<open>tsel (str (dot_px p) n) r = r\<close>,
  \<open>tsel0 (str (dot_px p) n) r = r\<close>,
  \<open>?vone = Gn \<and> sqrt k0 = 0\<close>,
  \<open>vmul ((\<lambda>t. ldot_val t) (mk k)) y1 = r \<and> sqrt n = 0\<close>,
  \<open>at_mon H w \<and> prd (dot_f H) \<and> sqrt k0 = 0\<close>,
  \<open>tsel0 (str2 (tsel1 (str3 (px p)) (dot_f H))) r = r \<and> at_mon H w \<and> sqrt k0 = 0\<close>,
  \<open>(\<lambda>t. dot_px t) p = n\<close>,
  \<open>on_real (pdot pl p)\<close>]
\<close>

text \<open>A \<open>Refine\<close> that the type of the node already satisfies leaves the type as it is
  (11.4): with \<open>t11_refine_again\<close> the var kind answers \<open>Refine\<close> again on \<open>?c grp\<close>, and the
  node is not examined again.  Read under a time limit: an engine that renames the type examines
  the node without end.\<close>

ML_val \<open>
let
  val ctxt =
    \<^context> |> Config.put Coercion_Prototype.enabled true |> Config.put T11_Kinds.refine_again true;
  fun rd ctxt' src =
    Exn.result (Timeout.apply (Time.fromSeconds 10) (Syntax.read_term ctxt'))
      (Syntax.implode_input src);
  fun lines src =
    [Input.string_of src,
     "  on:  " ^ T11_Setup.result ctxt (rd ctxt src),
     "  off: " ^ T11_Setup.result ctxt (rd (Config.put Subtyping.coercion_enabled false ctxt) src)];
in
  Prototype_Readings.check_lines ctxt "readings_t11_refine.txt"
    (maps lines [\<open>?vone = Gn\<close>, \<open>?vone = Gn \<and> sqrt k0 = 0\<close>])
end
\<close>

text \<open>Learning runs (D14): the attempt of 7.1 makes one, which the memo serves to the solver's
  first final round; two unrelated nodes of the kind share one.  With a node of the var kind in
  the same final round, its head reaches the learning run as a free variable: no "Unbound schematic
  variable", and the var kind is not asked there.\<close>

ML_val \<open>
T11_Setup.learning \<^context> "readings_t11_learning.txt"
 [\<open>(\<lambda>t. ldot_xpos t) (mk k) + r\<close>,
  \<open>(\<lambda>t. ldot_xpos t) (mk k) < sqrt 2\<close>,
  \<open>on_real ((\<lambda>t. ldot_xpos t) (mk k) + r) \<and> on_real ((\<lambda>t. ldot_xpos t) (mk j) + r2)\<close>,
  \<open>vmul ((\<lambda>t. ldot_val t) (mk k)) y1\<close>,
  \<open>vmul ((\<lambda>t. ldot_val t) (mk k)) y1 = r \<and> sqrt n = 0\<close>,
  \<open>(\<lambda>t. ldot_xpos t) (mk k) = i\<close>]
\<close>

text \<open>The last check (11.6) asks each kind about its decided nodes, and in its \<open>batch ()\<close> they
  stay nodes (11.2), so that a kind that makes its learning run there too finds its heads.  Here
  the learn kind makes its learning run on all its nodes before it decides, as the
  \<open>examine_final\<close> of dot_syntax (11.8); the last check's run is the second.\<close>

ML_val \<open>
T11_Setup.learning (Config.put T11_Kinds.learn_always true \<^context>)
  "readings_t11_last_check.txt"
 [\<open>(\<lambda>t. ldot_xpos t) (mk k) + r\<close>,
  \<open>on_real ((\<lambda>t. ldot_xpos t) (mk k) + r) \<and> on_real ((\<lambda>t. ldot_xpos t) (mk j) + r2)\<close>]
\<close>

text \<open>A final round with \<open>Choose\<close> only.  Strategy \<open>one\<close> answers for the first node in walk
  order, so the reading follows the order of the text (the exception of P4); strategy \<open>all\<close>, as
  concept's, answers for both nodes at once, and the choices conflict: the kind's report, with the
  coercions on (at -101) and off (at -1).\<close>

ML_val \<open>
T11_Setup.strategies \<^context> [\<open>vmul x1 y1 = vadd x1 y1\<close>, \<open>vadd x1 y1 = vmul x1 y1\<close>]
\<close>

text \<open>A kind that is not active looks at no head (11.2): the four kinds off, a text with the
  heads of all of them.  With the kinds on, a batch without a node is looked at only by the search
  for a node: the generation looks up no head.\<close>

ML_val \<open>
let
  val on = Config.put Coercion_Prototype.enabled true \<^context>;
  val off =
    on |> fold (fn c => Config.put c false)
      [T11_Kinds.field_active, T11_Kinds.learn_active, T11_Kinds.var_active,
       T11_Kinds.term_active];
  fun lines ctxt kinds src =
    let
      val counts as {recognized, ...} = T11_Kinds.new_counts ();
      val t = T11_Setup.read (T11_Kinds.Counts.put (SOME counts) ctxt) src;
    in
      [Input.string_of src ^ ", the kinds " ^ kinds, "  " ^ T11_Setup.result \<^context> t,
       "  " ^ string_of_int (! recognized) ^ " calls of recognize"]
    end;
in
  Prototype_Readings.check_lines \<^context> "readings_t11_inactive.txt"
    (lines off "off" \<open>on_real (ldot_xpos (dot_px p)) \<and> tsel ?vpick r = r\<close> @
      lines on "on" \<open>on_real (pn n)\<close>)
end
\<close>

end

end
