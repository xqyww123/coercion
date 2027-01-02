theory Coercion_Prototype_T11
  imports Coercion_Prototype_Test
begin

text \<open>T11 of the plan (13.5): deferred nodes, with stand-in kinds (\<^file>\<open>t11_kinds.ML\<close>).
  The texts are written with stand-in constants:
  \<^item> \<open>dot_f x\<close> is decided by the head of the type of its argument (kind \<open>field\<close>), as the field
    access \<open>x.f\<close> of dot_syntax; \<open>ldot_f x\<close> the same, when that type is only known after stage 0
    (kind \<open>learn\<close>, with a learning run; dot_syntax's D14 form).
  \<^item> \<open>vmul x y\<close> and \<open>vadd x y\<close>: a check at stage -200 makes each occurrence a schematic variable
    of its own, of type \<open>?t \<Rightarrow> ?t \<Rightarrow> ?t\<close> with \<open>?t\<close> a written parameter, the head of a node
    of a kind whose heads are schematic variables, each with candidates (kind \<open>var\<close>, with
    \<open>Refine\<close>; where no candidate unifies with the node's type, it asks \<open>fits\<close>); \<open>vrela x y\<close>
    and \<open>vrelb x y\<close> the same, of type \<open>?t \<Rightarrow> ?t \<Rightarrow> bool\<close>; \<open>?vpick\<close>, \<open>?vone\<close>, \<open>?vsq\<close>, \<open>?vl\<close>,
    \<open>?vz\<close>, \<open>?vf\<close>, \<open>?vsw\<close>, \<open>?vu\<close>, \<open>?vi\<close>, \<open>?vfa\<close>, \<open>?vfb\<close>, \<open>?vfs\<close>, \<open>?vfc\<close>, \<open>?vfd\<close>, \<open>?vfx\<close>,
    \<open>?vpc\<close>, \<open>?vpn\<close> and \<open>?vc\<close>, written as schematic variables, are heads of that kind of
    type \<open>?a\<close>.
  \<^item> \<open>vle x y\<close>: the same placeholder, of kind \<open>e2\<close> (active only under \<open>t11_e2\<close>): round 8's
    stand-in of concept's rule E2 for \<open>\<preceq>\<close>, whose candidates \<open>le1 O1\<close> and \<open>le2 O2\<close> hold variables
    of the text, the types of which it reads with \<open>inst\<close>.
  \<^item> \<open>tsel s x\<close>, \<open>tsel0 s x\<close> and \<open>tsel1 s x\<close> are decided by the term of their first argument
    \<open>s\<close> (kind \<open>term\<close>).
  \<^item> \<open>pdot pl x\<close> is decided as \<open>dot_px x\<close> is; the decided term does not use its first argument
    \<open>pl\<close> (kind \<open>payload\<close>, as dot_syntax's carrier with its payload).
  \<^item> \<open>lvl\<close>, \<open>cbs\<close>, \<open>fpx\<close>, \<open>fts\<close>, \<open>fts3\<close>, \<open>fts4\<close>, \<open>fid\<close>, \<open>fpxs\<close>, \<open>fmem\<close>, \<open>fsq\<close>,
    \<open>fzero\<close>, \<open>fall\<close>, \<open>fred\<close>, \<open>fsl\<close>, \<open>fkn\<close>, \<open>cwa\<close>, \<open>cwn\<close>, \<open>cwk\<close>, \<open>cws\<close>, \<open>capp2\<close>, \<open>fvr\<close>,
    \<open>ftb\<close>, \<open>fon\<close>, \<open>fxl\<close>, \<open>fxw\<close> are
    always decided to one term each (kind \<open>fixed\<close>, see \<open>fixed_table\<close> below).
  \<^item> \<open>wtag t\<close>: a check at stage -200 writes the written parameter \<open>?'k\<close> on \<open>t\<close> (\<open>wtag1\<close> and
    \<open>wtag2\<close> those of the kind \<open>e2\<close>, \<open>?'k1\<close> and \<open>?'k2\<close>); \<open>wpick\<close> is
    decided by the type \<open>?'k\<close> reads as, which its kind reads with \<open>inst\<close> (kind \<open>tagged\<close>):
    \<open>pkn\<close>, \<open>pki\<close> or \<open>pkr\<close> for \<open>nat\<close>, \<open>int\<close> or \<open>real\<close>, written at \<open>?'k\<close>;
    \<open>wpickf\<close> the same, but only in a final round (kind \<open>tagged_final\<close>).
  \<^item> \<open>cref\<close>, a negative control of the audit of R1 (kind \<open>refine_then\<close>, active only under
    \<open>t11_controls\<close>): it answers \<open>Refine (nat \<Rightarrow> bool)\<close>, then decides \<open>on_real\<close>, whose typing is no
    instance of that answer (it breaks the guarantee of 11.2 on the typing of the decided
    application).\<close>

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
  ladd :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"
  lvl :: "'a \<Rightarrow> 'b \<Rightarrow> 'c"
  wtag :: "'a \<Rightarrow> 'a"
  wpick :: 'a
  pkn :: nat
  pki :: int
  pkr :: real
  cbs :: "'a \<Rightarrow> 'b"
  fpx :: "'a \<Rightarrow> 'b"
  fts :: "'a \<Rightarrow> 'b \<Rightarrow> 'c"
  fmem :: "'a \<Rightarrow> 'b"
  fsq :: "'a \<Rightarrow> 'b"
  pint :: "int \<Rightarrow> bool"
  okp :: "'q \<Rightarrow> bool"
  pw :: "'b \<Rightarrow> ('b \<Rightarrow> bool) \<Rightarrow> bool"
  cin :: int
  cwa :: "'z \<Rightarrow> bool"
  cwn :: "'z \<Rightarrow> bool"
  cwk :: "'z \<Rightarrow> bool"
  cws :: "'z \<Rightarrow> bool"
  capp2 :: "('a \<Rightarrow> 'b) \<Rightarrow> ('b \<Rightarrow> bool) \<Rightarrow> bool"
  ap3 :: "'x \<Rightarrow> ('x \<Rightarrow> 'y) \<Rightarrow> ('y \<Rightarrow> bool) \<Rightarrow> bool"
  cia :: int
  fzero :: 'a
  fts3 :: "'a \<Rightarrow> 'b"
  fall :: "'a \<Rightarrow> bool"
  ftb :: "'a \<Rightarrow> bool"
  fid :: "'a \<Rightarrow> 'b"
  fpxs :: "'a \<Rightarrow> sx"
  fts4 :: "'a \<Rightarrow> 'b \<Rightarrow> 'c"
  fred :: bool
  app2r :: "('x \<Rightarrow> 'y) \<Rightarrow> 'x \<Rightarrow> 'y"
  wpickf :: 'a
  fkn :: "'a \<Rightarrow> bool"
  fsl :: bool
  aps :: "'x \<Rightarrow> ('x \<Rightarrow> bool) \<Rightarrow> bool"
  fvr :: "'a \<Rightarrow> bool"
  cref :: "'a \<Rightarrow> bool"
  fon :: "'a \<Rightarrow> 'b"

text \<open>Heads whose decided terms drop or copy an argument (plan section 3 item 26), the forms in
  which a decided term writes types (section 3 item 27, D7 (a)), and a decided term with a node
  under an abstraction of its own (\<open>fbv\<close>: the binders that the node's report is given, section 1
  item 49).\<close>

typedecl 'a fam

consts
  pick2 :: "'a \<Rightarrow> 'b \<Rightarrow> 'c"
  fdup :: "'a \<Rightarrow> bool"
  fdup2 :: "'a \<Rightarrow> bool"
  hnum :: "'a::numeral \<Rightarrow> bool"
  fhn :: "'a \<Rightarrow> bool"
  hnt :: "nat \<Rightarrow> bool"
  ftt :: "'a \<Rightarrow> bool"
  egs :: "'a grp \<Rightarrow> 'a set"
  pickr :: "'a fam \<Rightarrow> 'b"
  gpk :: "'a grp"
  ggrp :: "'b grp \<Rightarrow> bool"
  fgx :: "'a \<Rightarrow> bool"
  fwf :: "'a \<Rightarrow> bool"
  fwc :: "'a \<Rightarrow> bool"
  fws :: "'a \<Rightarrow> bool"
  fwd :: "'a \<Rightarrow> bool"
  fbv :: "'a \<Rightarrow> bool"
  pxa :: "'a \<Rightarrow> bool"
  pxb :: "'a \<Rightarrow> bool"
  pfz :: "'a \<Rightarrow> bool"

text \<open>The candidates of the texts of \<open>fits\<close> (plan section 1 item 48): \<open>ppl\<close> and \<open>pmi\<close> permit
  and forbid a coercion on their operand; \<open>vrela\<close> and \<open>vrelb\<close> are placeholders of the written
  type \<open>?t \<Rightarrow> ?t \<Rightarrow> bool\<close>, as \<open>vmul\<close> is of \<open>?t \<Rightarrow> ?t \<Rightarrow> ?t\<close>; \<open>ff1\<close>, \<open>ff2\<close>, \<open>fg\<close>, \<open>fh\<close> and \<open>fP\<close> are
  those of the re-review's G1, G2 and IMPL-3 (MLML \<open>stage3/fits_review/\<close>); \<open>fxl\<close> is decided to
  \<open>\<lambda>a. a = [a]\<close>, \<open>fxw\<close> to \<open>\<lambda>(a::'c list) (b::'c). True\<close>.  Round 8's text for \<open>\<preceq>\<close>: \<open>vle\<close>, a
  placeholder of the same written type, decided by the stand-in of rule E2 to \<open>le1 O1\<close> or
  \<open>le2 O2\<close>, the types of \<open>O1\<close> and \<open>O2\<close> written by \<open>wtag1\<close> and \<open>wtag2\<close>.\<close>

typedecl 'a ord1
typedecl 'a ord2

consts
  pnat :: "nat \<Rightarrow> bool"
  ppl :: "int \<Rightarrow> bool"
  pmi :: "int \<Rightarrow> bool"
  pnr :: "nat \<Rightarrow> int \<Rightarrow> bool"
  vrela :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  vrelb :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  ff1 :: "nat \<Rightarrow> 'a \<Rightarrow> bool"
  ff2 :: "int \<Rightarrow> 'a \<Rightarrow> bool"
  fg :: "'b \<Rightarrow> int \<Rightarrow> bool"
  fh :: "'b \<Rightarrow> bool"
  fP :: "bool \<Rightarrow> bool"
  fxl :: "'a \<Rightarrow> bool"
  fxw :: "'a \<Rightarrow> 'b \<Rightarrow> bool"
  le1 :: "'a ord1 \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
  le2 :: "'a ord2 \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
  car1 :: "'a ord1 \<Rightarrow> 'a set"
  car2 :: "'a ord2 \<Rightarrow> 'a set"
  on_complex :: "complex \<Rightarrow> bool"
  wtag1 :: "'a \<Rightarrow> 'a"
  wtag2 :: "'a \<Rightarrow> 'a"
  vle :: "'a \<Rightarrow> 'a \<Rightarrow> bool"

declare [[coercion_args ppl +]] [[coercion_args pmi -]] [[coercion_args fxl -]]

text \<open>Real abbreviations, to compare with heads decided to the same terms; for input only, so that
  the readings print without them.\<close>

abbreviation (input) pick2c :: "'a \<Rightarrow> 'b \<Rightarrow> 'a" where "pick2c a b \<equiv> a"
abbreviation (input) fdupc :: "'a \<Rightarrow> bool" where "fdupc a \<equiv> okp a \<and> okp a"
abbreviation (input) fdup2c :: "real \<Rightarrow> bool" where "fdup2c a \<equiv> on_real a \<and> okp a"
abbreviation (input) gxc :: "real \<Rightarrow> bool" where "gxc a \<equiv> on_real (id a)"
abbreviation (input) cbsc :: "'a \<Rightarrow> bool" where "cbsc a \<equiv> bsel a"

adhoc_overloading mk \<rightleftharpoons> mkP

text \<open>\<open>at_mon G m\<close>: the type of \<open>G\<close> is an equation, \<open>m\<close> stands where a monoid of the same
  type argument is expected.\<close>

declare [[coercion_args at_mon -]]

text \<open>A node under \<open>bsel\<close> is in a position that forbids coercions.\<close>

declare [[coercion_args bsel -]]

text \<open>Nodes whose decisions type two variables that C0 typed with one first-use type: under an
  earlier version these texts ended in the internal Fail of \<open>enter_first_use\<close>, because the
  substitution that the first-use pass starts from shared a parameter that the state does not
  (MLML \<open>stage3/legacy_followups/fail_probe\<close>).  \<open>pxa\<close> and \<open>pxb\<close> are decided to a slot at
  \<open>int list\<close> and \<open>nat list\<close>; \<open>pfz\<close> to a term that writes types on the batch's \<open>xs9\<close> and
  \<open>ys9\<close>.  The last two texts write the types on the first occurrences; mirrored, the written types
  stand on later occurrences, where they are coercion targets (plan 7.2 step 2b), so in the first
  of them \<open>xs9\<close> gets its first-use type \<open>nat list\<close>.\<close>

declare [[coercion_args pxa -]] [[coercion_args pxb -]] [[coercion_args pfz -]]

text \<open>A carrier of a field access forbids a coercion on its object (11.8).\<close>

declare [[coercion_args dot_px -]] [[coercion_args dot_pq -]] [[coercion_args dot_ih -]]
  [[coercion_args dot_mem -]] [[coercion_args dot_parent -]] [[coercion_args dot_carrier -]]
  [[coercion_args dot_subs -]] [[coercion_args dot_f -]] [[coercion_args dot_g -]]
  [[coercion_args ldot_xpos -]] [[coercion_args ldot_val -]]

text \<open>The carrier of dot_syntax with its payload (11.8): the payload and the object are equations.\<close>

declare [[coercion_args pdot - -]]

text \<open>Heads that forbid a coercion on their operand (round 10's probe 1, and the decided terms
  that write types for the errors of section 12).\<close>

declare [[coercion_args cwa -]] [[coercion_args cwn -]] [[coercion_args cwk -]]
  [[coercion_args cws -]]

text \<open>Heads whose operands are equations, so that their types do not wait on subtype constraints.\<close>

declare [[coercion_args fid -]] [[coercion_args fts4 - -]]

text \<open>A function whose operand is an equation: no coercion is inserted on it.\<close>

declare [[coercion_args app2r -]]

text \<open>The operand of the negative control \<open>cref\<close> is an equation, so that the node is examined at a
  fixpoint while the type of its argument is open, and its \<open>Refine\<close> is applied there.\<close>

declare [[coercion_args cref -]]

ML_file \<open>t11_kinds.ML\<close>
ML_file \<open>prototype_audit.ML\<close>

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
  ("vone", [const \<^const_name>\<open>one_ng\<close>, const \<^const_name>\<open>one_ig\<close>]),
  ("vsq", [const \<^const_name>\<open>pn\<close>]),
  ("vl", [const \<^const_name>\<open>ladd\<close>]),
  (*constants and an inner slot without types: in the one reading of the head (11.2) their
    instances and the slot are the same in every node's copy*)
  ("vz",
    [Abs ("x", TVar (("'a", 0), []),
      HOLogic.mk_imp (Const (\<^const_name>\<open>okp\<close>, dummyT) $ Bound 0,
        Const (\<^const_name>\<open>All\<close>, dummyT) $
          Abs ("z", dummyT, Const (\<^const_name>\<open>okp\<close>, dummyT) $ Bound 0)))]),
  (*a node of the field kind in the term*)
  ("vf", [Abs ("x", \<^typ>\<open>pt\<close>, const \<^const_name>\<open>dot_px\<close> $ Bound 0)]),
  (*two outermost abstractions: a node with one argument keeps the second*)
  ("vsw",
    let
      val ladd = const \<^const_name>\<open>ladd\<close>;
      val a = domain_type (fastype_of ladd);
    in [Abs ("a", a, Abs ("c", a, ladd $ Bound 0 $ Bound 1))] end),
  (*a node of the fixed kind in the term, decided to a term whose result type its argument does
    not fix: in the one reading of the head that node's head has one instance*)
  ("vu",
    let val fon = const \<^const_name>\<open>fon\<close>
    in [Abs ("x", domain_type (fastype_of fon), fon $ Bound 0)] end),
  (*an outermost slot without a type*)
  ("vi", [Abs ("x", dummyT, Bound 0)]),
  (*terms that drop their operand, of the types nat grp \<Rightarrow> nat set and int grp \<Rightarrow> int set: the
    generalization ?g grp \<Rightarrow> ?g set ties the operand to the result*)
  ("vep",
    map (fn T => Abs ("G", Type (\<^type_name>\<open>grp\<close>, [T]),
        Const (\<^const_name>\<open>bot_class.bot\<close>, HOLogic.mk_setT T)))
      [\<^typ>\<open>nat\<close>, \<^typ>\<open>int\<close>]),
  (*the texts of fits, where no candidate unifies with the node's type: exactly one fits, several,
    none; a slot with a written type, which the trial equates with the operand's type; heads with
    the entries + and -; the nodes of one placeholder at nat and int; an untyped operand; the
    example of 11.4*)
  ("vfa", [const \<^const_name>\<open>pint\<close>, HOLogic.Not]),
  ("vfb", [const \<^const_name>\<open>pint\<close>, const \<^const_name>\<open>on_real\<close>]),
  ("vfs", [Abs ("a", \<^typ>\<open>int\<close>, const \<^const_name>\<open>pint\<close> $ Bound 0), const \<^const_name>\<open>on_real\<close>]),
  ("vfc", [const \<^const_name>\<open>ppl\<close>, const \<^const_name>\<open>pmi\<close>]),
  ("vfd", [const \<^const_name>\<open>pint\<close>, const \<^const_name>\<open>ppl\<close>]),
  ("vfx", [const \<^const_name>\<open>pnat\<close>, const \<^const_name>\<open>on_real\<close>]),
  ("vrela", [Const (\<^const_name>\<open>less_eq\<close>, \<^typ>\<open>real \<Rightarrow> real \<Rightarrow> bool\<close>), HOLogic.imp]),
  ("vrelb",
    [const \<^const_name>\<open>pnr\<close>, Const (\<^const_name>\<open>less_eq\<close>, \<^typ>\<open>real \<Rightarrow> real \<Rightarrow> bool\<close>)]),
  (*the re-review's G1 (c untyped), G2 (the declared n for c) and IMPL-3, each candidate with a
    variable of the text*)
  ("vpc", map (fn c => const c $ Free ("c", dummyT)) [\<^const_name>\<open>ff1\<close>, \<^const_name>\<open>ff2\<close>]),
  ("vpn", map (fn c => const c $ Free ("n", dummyT)) [\<^const_name>\<open>ff1\<close>, \<^const_name>\<open>ff2\<close>]),
  ("vc",
    let val u = TVar (("'u", 0), []) in
     [Abs ("u", u, const \<^const_name>\<open>fg\<close> $ Bound 0 $ Free ("y3", dummyT)),
      Abs ("u", u, const \<^const_name>\<open>fh\<close> $ Bound 0)]
    end)];

val placeholders =
 [(\<^const_name>\<open>vmul\<close>, ("vmul", T11_Kinds.operation)),
  (\<^const_name>\<open>vadd\<close>, ("vadd", T11_Kinds.operation)),
  (\<^const_name>\<open>vrela\<close>, ("vrela", T11_Kinds.relation)),
  (\<^const_name>\<open>vrelb\<close>, ("vrelb", T11_Kinds.relation)),
  (\<^const_name>\<open>vle\<close>, ("vle", T11_Kinds.relation))];

(*the written parameters on the terms of wtag, wtag1 and wtag2*)
val wk1 = TVar (("?'k", 1), []);
val wk2 = TVar (("?'k", 2), []);
val tag_params =
 [(\<^const_name>\<open>wtag\<close>, T11_Kinds.tag_param), (\<^const_name>\<open>wtag1\<close>, wk1),
  (\<^const_name>\<open>wtag2\<close>, wk2)];

(*the candidates of the e2 kind for vle*)
val e2_candidates =
  let val a = TVar (("'a", 0), []) in
   [(const \<^const_name>\<open>le1\<close> $ Free ("O1", dummyT),
      (wk1, Type (\<^type_name>\<open>ord1\<close>, [a]) --> a --> a --> HOLogic.boolT)),
    (const \<^const_name>\<open>le2\<close> $ Free ("O2", dummyT),
      (wk2, Type (\<^type_name>\<open>ord2\<close>, [a]) --> a --> a --> HOLogic.boolT))]
  end;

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
      const \<^const_name>\<open>sop2\<close>),
    (const \<^const_name>\<open>str3\<close> $ (const \<^const_name>\<open>px\<close> $ Bound 1), const \<^const_name>\<open>sop1\<close>),
    (const \<^const_name>\<open>str2\<close> $ (const \<^const_name>\<open>px\<close> $ free "p"), const \<^const_name>\<open>sop\<close>),
    (const \<^const_name>\<open>str2\<close> $
      (const \<^const_name>\<open>str2\<close> $ (const \<^const_name>\<open>px\<close> $ (const \<^const_name>\<open>pq\<close> $ free "q"))),
      const \<^const_name>\<open>sop\<close>),
    (const \<^const_name>\<open>str2\<close> $ (const \<^const_name>\<open>px\<close> $ free "pz"), const \<^const_name>\<open>sop\<close>)]
  end;

(*the terms of the fixed kind's heads; ?'w and ?'z are written parameters*)
val fixed_table =
  let
    val w = TVar (("?'w", 0), []);
    val pw = Const (\<^const_name>\<open>pw\<close>, w --> (w --> \<^typ>\<open>bool\<close>) --> \<^typ>\<open>bool\<close>);
    fun abs t = Abs ("a", dummyT, t);
    fun apart k = Term.map_types (Logic.incr_tvar k);
    fun cw u =
      abs (HOLogic.mk_imp
        (const \<^const_name>\<open>okp\<close> $ Bound 0, pw $ u $ const \<^const_name>\<open>on_real\<close>));
  in
   [(\<^const_name>\<open>lvl\<close>, abs (Abs ("b", dummyT, const \<^const_name>\<open>ladd\<close> $ Bound 1 $ Bound 0))),
    (\<^const_name>\<open>cbs\<close>, const \<^const_name>\<open>bsel\<close>),
    (\<^const_name>\<open>fpx\<close>, abs (const \<^const_name>\<open>dot_px\<close> $ Bound 0)),
    (\<^const_name>\<open>fts\<close>,
      abs (Abs ("b", dummyT,
        const \<^const_name>\<open>tsel1\<close> $ (const \<^const_name>\<open>str3\<close> $ (const \<^const_name>\<open>px\<close> $ Bound 1)) $
          Bound 0))),
    (\<^const_name>\<open>fts3\<close>,
      abs (const \<^const_name>\<open>tsel0\<close> $ (const \<^const_name>\<open>str2\<close> $ Bound 0))),
    (\<^const_name>\<open>fts4\<close>,
      abs (const \<^const_name>\<open>tsel0\<close> $ (const \<^const_name>\<open>str2\<close> $ Bound 0))),
    (\<^const_name>\<open>fid\<close>, abs (Bound 0)),
    (*the type variables of a decided term are one instance: each constant has its own*)
    (\<^const_name>\<open>fpxs\<close>,
      abs (const \<^const_name>\<open>str2\<close> $
        (apart 1 (const \<^const_name>\<open>dot_px\<close>) $ (apart 2 (const \<^const_name>\<open>dot_pq\<close>) $ Bound 0)))),
    (\<^const_name>\<open>fmem\<close>, abs (const \<^const_name>\<open>dot_mem\<close> $ Bound 0)),
    (\<^const_name>\<open>fzero\<close>, Const (\<^const_name>\<open>zero_class.zero\<close>, TVar (("?'z", 0), []))),
    (\<^const_name>\<open>fall\<close>,
      abs (const \<^const_name>\<open>All\<close> $ Abs ("z", dummyT,
        const \<^const_name>\<open>okp\<close> $ (const \<^const_name>\<open>ladd\<close> $ Bound 0 $ Bound 1)))),
    (\<^const_name>\<open>ftb\<close>,
      abs (const \<^const_name>\<open>All\<close> $ Abs ("z", dummyT,
        const \<^const_name>\<open>okp\<close> $
          (const \<^const_name>\<open>tsel1\<close> $
            (const \<^const_name>\<open>str3\<close> $ (const \<^const_name>\<open>px\<close> $ Bound 1)) $ Bound 0)))),
    (\<^const_name>\<open>fsq\<close>, abs (Var (("vsq", 0), dummyT) $ Bound 0)),
    (\<^const_name>\<open>fkn\<close>,
      abs (HOLogic.mk_imp (const \<^const_name>\<open>okp\<close> $ Bound 0,
        apart 1 (const \<^const_name>\<open>okp\<close>) $ Const (\<^const_name>\<open>pkn\<close>, T11_Kinds.tag_param)))),
    (\<^const_name>\<open>fred\<close>,
      const \<^const_name>\<open>app2r\<close> $ Abs ("w", dummyT, const \<^const_name>\<open>on_real\<close> $ Bound 0) $
        (const \<^const_name>\<open>The\<close> $ Abs ("q", dummyT, const \<^const_name>\<open>pint\<close> $ Bound 0))),
    (\<^const_name>\<open>fsl\<close>,
      const \<^const_name>\<open>aps\<close> $
        (const \<^const_name>\<open>The\<close> $ Abs ("q", dummyT, const \<^const_name>\<open>pint\<close> $ Bound 0)) $
        Abs ("w", dummyT, HOLogic.mk_imp (const \<^const_name>\<open>okp\<close> $ Bound 0,
          const \<^const_name>\<open>on_real\<close> $ Bound 0))),
    (\<^const_name>\<open>cwa\<close>, cw (const \<^const_name>\<open>undefined\<close>)),
    (\<^const_name>\<open>cwn\<close>, cw (const \<^const_name>\<open>cin\<close>)),
    (*on_real written at the written parameter that wtag writes; a type written on the slot*)
    (\<^const_name>\<open>cwk\<close>,
      abs (HOLogic.mk_conj (const \<^const_name>\<open>okp\<close> $ Bound 0,
        Const (\<^const_name>\<open>on_real\<close>, T11_Kinds.tag_param) $ const \<^const_name>\<open>pkr\<close>))),
    (\<^const_name>\<open>cws\<close>, Abs ("a", \<^typ>\<open>nat\<close>, const \<^const_name>\<open>okp\<close> $ Bound 0)),
    (\<^const_name>\<open>capp2\<close>, const \<^const_name>\<open>ap3\<close> $ const \<^const_name>\<open>cia\<close>),
    (*r: a variable that only the decided term brings in*)
    (\<^const_name>\<open>fvr\<close>,
      abs (const \<^const_name>\<open>on_real\<close> $
        (const \<^const_name>\<open>ladd\<close> $ Bound 0 $ Free ("r", dummyT)))),
    (*the second argument dropped*)
    (\<^const_name>\<open>pick2\<close>, abs (Abs ("b", dummyT, Bound 1))),
    (*the argument copied*)
    (\<^const_name>\<open>fdup\<close>,
      abs (HOLogic.mk_conj (const \<^const_name>\<open>okp\<close> $ Bound 0,
        apart 1 (const \<^const_name>\<open>okp\<close>) $ Bound 0))),
    (\<^const_name>\<open>fdup2\<close>,
      abs (HOLogic.mk_conj (const \<^const_name>\<open>on_real\<close> $ Bound 0,
        const \<^const_name>\<open>okp\<close> $ Bound 0))),
    (\<^const_name>\<open>hnum\<close>, abs \<^term>\<open>True\<close>),
    (\<^const_name>\<open>pxa\<close>, Abs ("a", \<^typ>\<open>int list\<close>, \<^term>\<open>True\<close>)),
    (\<^const_name>\<open>pxb\<close>, Abs ("a", \<^typ>\<open>nat list\<close>, \<^term>\<open>True\<close>)),
    (\<^const_name>\<open>pfz\<close>,
      abs (HOLogic.mk_conj (const \<^const_name>\<open>okp\<close> $ Free ("xs9", \<^typ>\<open>int list\<close>),
        apart 1 (const \<^const_name>\<open>okp\<close>) $ Free ("ys9", \<^typ>\<open>nat list\<close>)))),
    (*a node found in the decided term, holding the argument, which its own decided term drops*)
    (\<^const_name>\<open>fhn\<close>, abs (const \<^const_name>\<open>hnt\<close> $ Bound 0)),
    (\<^const_name>\<open>hnt\<close>, abs \<^term>\<open>True\<close>),
    (*the argument copied into two nodes of the term kind*)
    (\<^const_name>\<open>ftt\<close>,
      let
        fun sel z =
          const \<^const_name>\<open>tsel0\<close> $ (apart 1 (const \<^const_name>\<open>str2\<close>) $ Bound 0) $ z;
      in abs (HOLogic.mk_eq (sel \<^term>\<open>0::real\<close>, sel \<^term>\<open>1::real\<close>)) end),
    (\<^const_name>\<open>egs\<close>, abs (const \<^const_name>\<open>bot_class.bot\<close>)),
    (\<^const_name>\<open>fgx\<close>,
      abs (const \<^const_name>\<open>on_real\<close> $ (const \<^const_name>\<open>id\<close> $ Bound 0))),
    (*a type written on a free variable, a type constraint, a type on a slot*)
    (\<^const_name>\<open>fwf\<close>,
      abs (const \<^const_name>\<open>okp\<close> $
        (const \<^const_name>\<open>ladd\<close> $ Bound 0 $ Free ("rw", \<^typ>\<open>real\<close>)))),
    (\<^const_name>\<open>fwc\<close>,
      abs (const \<^const_name>\<open>okp\<close> $
        (Const ("_type_constraint_", \<^typ>\<open>real \<Rightarrow> real\<close>) $ Bound 0))),
    (\<^const_name>\<open>fws\<close>,
      abs (const \<^const_name>\<open>aps\<close> $ Bound 0 $
        Abs ("w", \<^typ>\<open>real\<close>, const \<^const_name>\<open>on_real\<close> $ Bound 0))),
    (*a type constraint around a declared variable (n :: nat in the context of the texts)*)
    (\<^const_name>\<open>fwd\<close>,
      abs (const \<^const_name>\<open>okp\<close> $
        (const \<^const_name>\<open>ladd\<close> $ Bound 0 $
          (Const ("_type_constraint_", \<^typ>\<open>real \<Rightarrow> real\<close>) $ Free ("n", dummyT))))),
    (*a node of the var kind under the decided term's abstraction s, undecided (the argument's
      type nat fits both candidates of ?vfb only through coercions)*)
    (\<^const_name>\<open>fbv\<close>,
      abs (HOLogic.mk_conj (const \<^const_name>\<open>okp\<close> $ Bound 0,
        const \<^const_name>\<open>All\<close> $
          Abs ("s", \<^typ>\<open>nat\<close>, Var (("vfb", 0), dummyT) $ Bound 0)))),
    (*a result type that the argument does not fix*)
    (\<^const_name>\<open>fon\<close>,
      abs (const \<^const_name>\<open>of_nat\<close> $ (const \<^const_name>\<open>pn\<close> $ Bound 0))),
    (*a type that nests without end, as in x = [x]*)
    (\<^const_name>\<open>fxl\<close>,
      abs (Const (\<^const_name>\<open>HOL.eq\<close>, dummyT) $ Bound 0 $
        (Const (\<^const_name>\<open>Cons\<close>, dummyT) $ Bound 0 $ Const (\<^const_name>\<open>Nil\<close>, dummyT)))),
    (*the same, in types the term writes on its abstractions and arguments it drops*)
    (\<^const_name>\<open>fxw\<close>,
      let val c = TVar (("'c", 0), []) in
        Abs ("a", HOLogic.listT c, Abs ("b", c, \<^Const>\<open>True\<close>))
      end)]
  end;

(*the result kind's term: the operand dropped, its type written on the abstraction, the type
  variable 'a shared with the result*)
val result_table =
  let val a = TVar (("'a", 0), []) in
   [(\<^type_name>\<open>grp\<close>,
      Abs ("K", Type (\<^type_name>\<open>fam\<close>, [a]), Const (\<^const_name>\<open>gpk\<close>, Type (\<^type_name>\<open>grp\<close>, [a]))))]
  end;

val tagged_table =
 [(\<^type_name>\<open>nat\<close>, \<^const_name>\<open>pkn\<close>), (\<^type_name>\<open>int\<close>, \<^const_name>\<open>pki\<close>),
  (\<^type_name>\<open>real\<close>, \<^const_name>\<open>pkr\<close>)];

(*the checks before the engine*)
fun stage_before ts ctxt =
  let
    val (ts', changed) =
      fold (fn check => fn (us, changed) =>
          (case check us ctxt of SOME (us', _) => (us', true) | NONE => (us, changed)))
        [T11_Kinds.placeholders placeholders, T11_Kinds.tags tag_params,
         T11_Kinds.retype \<^const_name>\<open>card\<close>]
        (ts, false);
  in if changed then SOME (ts', ctxt) else NONE end;

(*every kind notes its calls of decided for T17*)
fun add_node_kind name = Deferred_Node.add_node_kind name o T11_Kinds.recording name;

val _ =
  Theory.setup (Context.theory_map
   (add_node_kind "field"
      (T11_Kinds.field_kind "field" T11_Kinds.field_active false field_heads fields) #>
    add_node_kind "learn"
      (T11_Kinds.field_kind "learn" T11_Kinds.learn_active true learn_heads fields) #>
    add_node_kind "var" (T11_Kinds.var_kind var_table) #>
    add_node_kind "term"
      (T11_Kinds.term_kind [\<^const_name>\<open>tsel\<close>, \<^const_name>\<open>tsel0\<close>, \<^const_name>\<open>tsel1\<close>]
        term_keys (const \<^const_name>\<open>sop_d\<close>)) #>
    add_node_kind "payload" (T11_Kinds.payload_kind \<^const_name>\<open>pdot\<close> fields "px") #>
    add_node_kind "fixed" (T11_Kinds.fixed_kind fixed_table) #>
    add_node_kind "tagged"
      (T11_Kinds.tagged_kind "tagged" \<^const_name>\<open>wpick\<close> false tagged_table) #>
    add_node_kind "tagged_final"
      (T11_Kinds.tagged_kind "tagged_final" \<^const_name>\<open>wpickf\<close> true tagged_table) #>
    add_node_kind "refine_then"
      (T11_Kinds.refine_then_kind \<^const_name>\<open>cref\<close> \<^typ>\<open>nat \<Rightarrow> bool\<close>
        (const \<^const_name>\<open>on_real\<close>)) #>
    add_node_kind "result" (T11_Kinds.result_kind \<^const_name>\<open>pickr\<close> result_table) #>
    add_node_kind "e2" (T11_Kinds.e2_kind ["vle"] e2_candidates) #>
    Syntax_Phases.term_check' ~200 "t11_before" stage_before));

(*the batch of parsed texts as the checks after stage -200 see it (t11_retype, which needs the
  TYPE terms of the positions, aside)*)
fun batch_terms ctxt ts =
  let
    val ts' = (case stage_before ts ctxt of SOME (us, _) => us | _ => ts);
    val (_, raw) = Proof_Context.prepare_sorts ctxt ts';
    val (us, ps) = Type_Infer_Context.prepare_positions ctxt raw;
  in us @ map (Logic.mk_type o snd) ps end;

fun batch_term ctxt t = batch_terms ctxt [t];

fun batch ctxt src = batch_term ctxt (Syntax.parse_term ctxt (Syntax.implode_input src));

fun result ctxt (Exn.Res t) = Prototype_Readings.show ctxt t
  | result _ (Exn.Exn (ERROR msg)) = "ERROR " ^ hd (split_lines msg)
  | result _ (Exn.Exn exn) = "EXCEPTION " ^ Runtime.exn_message exn;

fun read ctxt src = Exn.result (fn () => Syntax.read_term ctxt (Syntax.implode_input src)) ();

(*the switch t11_probe_fits on, the recorded files only compared (13.5)*)
fun probed ctxt =
  ctxt |> Config.put T11_Kinds.probe_fits true |> Config.put Prototype_Readings.record false;

(*a test, then the same test under t11_probe_fits: a trial changes nothing*)
fun with_probe test ctxt =
  (test ctxt; test (probed ctxt) handle ERROR msg => error ("Under t11_probe_fits:\n" ^ msg));

(*the solver's counts on the batch of a text (of the attempt when it reads the text), recorded for
  the reference version; the solver of the context counts the same, and so does the solver "auto"
  wherever its incremental solver takes over (T14 (d)), but for the parameters visited for
  condition 3, which the two versions count differently (13.3).  Under t11_probe_fits each of
  them counts the same of what no trial does: solves, final rounds and examinations (13.5)*)
fun counts ctxt name srcs = Prototype_Readings.recorded ctxt name (fn ctxt =>
  let
    val ctxt' = Config.put Coercion_Inference.coercion_legacy false ctxt;
    val reference = Config.put Coercion_Inference.solver "reference" ctxt';
    fun get ctxt'' src = Coercion_Inference.infer_counts ctxt'' (batch ctxt'' src);
    fun show cs = "  " ^ commas (map (fn (name, n) => string_of_int n ^ " " ^ name) cs);
    val shared = filter_out (equal "parameters visited for condition 3" o #1);
    val untried = filter (member (op =) ["solves", "final rounds", "examinations"] o #1);
    val solvers =
      ("the solver of the context", ctxt') ::
        map (fn (name, auto) => ("the solver \"auto\" taking over " ^ name, auto ctxt'))
          Prototype_Readings.takeovers;
    (*each solver runs once unprobed; the runs are shared by the record, the check against the
      reference and the probe's check*)
    fun check src =
      let
        fun run (name, ctxt'') = (name, ctxt'', get ctxt'' src);
        val reference_run as (_, _, cs) = run ("the reference solver", reference);
        val runs = map run solvers;
        fun failure what cs' = SOME (Input.string_of src ^ ": " ^ what ^ show cs');
        val differs =
          runs |> get_first (fn (name, _, cs') =>
            if shared cs = shared cs' then NONE else failure (name ^ " counts") cs');
        val probe_differs =
          (reference_run :: runs) |> get_first (fn (name, ctxt'', cs') =>
            let val cs'' = get (probed ctxt'') src in
              if untried cs' = untried cs'' then NONE
              else failure (name ^ " counts under t11_probe_fits") cs''
            end);
      in ([Input.string_of src, show cs], the_list differs @ the_list probe_differs) end;
  in map check srcs |> split_list |> apply2 flat end);

(*the learning runs of one reading, and the calls of the var kind inside them*)
fun learning ctxt name srcs = Prototype_Readings.check_lines ctxt name (fn ctxt =>
  let
    val ctxt' = Config.put Coercion_Inference.coercion_legacy false ctxt;
    fun line src =
      let
        val counts as {learning_runs, examined_in_learning, ...} = T11_Kinds.new_counts ();
        val r = read (T11_Kinds.Counts.put (SOME counts) ctxt') src;
      in
        [Input.string_of src, "  " ^ result ctxt r,
         "  " ^ string_of_int (! learning_runs) ^ " learning runs, " ^
          string_of_int (! examined_in_learning) ^ " calls of the var kind in learning runs"]
      end;
  in maps line srcs end);

end;
\<close>

context
  fixes p :: pt and q :: pt2 and r r2 :: real and ns xs :: "nat list" and n k0 :: nat
    and b :: bool and G K :: "'a grp" and M :: "'a mon" and R :: "'a rng" and y :: "'a yt"
    and Hs :: "real grp list" and Hg :: "'a grp list" and p0 q0 :: nat and ps :: "pt list"
    and rs :: "real list" and Gn :: "nat grp" and i :: int and fs :: "(nat \<Rightarrow> real) list"
    and Kf :: "'a fam"
begin

text \<open>The readings, with stock's (a batch with a node is read by the engine under either setting,
  11.7) and the properties of the engine's tests (P2 among them: a text that needs no coercion is
  read the same with the coercions off, at stage 0, as on).  Every T11 test runs a second time
  under \<open>t11_probe_fits\<close>, where each kind asks \<open>fits\<close> for the term of each \<open>Decide\<close> it answers,
  and the var kind also for each candidate, and answers as without it: the records are the same,
  and so are the counts that no trial makes (13.5; \<open>T11_Setup.with_probe\<close>).  Two effects of a
  trial are expected: one that meets the guard ends the inference in E6 (7.4), as \<open>fxl x\<close> shows
  (below), whose record is the same with and without the switch; and under \<open>auto\<close> the reads of
  the trials move the hand-over to the incremental solver, where T14 (d) keeps the readings, and the
  counts are compared only in what no trial makes (solves, final rounds, examinations; learning
  runs in their records), for each hand-over of \<^ML>\<open>Prototype_Readings.takeovers\<close>.

  The texts of \<open>fits\<close> (plan section 1 item 48), where the var kind asks it because no candidate
  unifies with the node's type (the last texts of the list): exactly one fits (\<open>?vfa n\<close>: \<open>pint\<close>,
  not \<open>Not\<close>); several (\<open>?vfb n\<close>) and none (\<open>?vfa r\<close>), ending in the kind's report; an untyped
  operand (\<open>vrela u n\<close>, whose candidate \<open>(\<le>)\<close> at \<open>real\<close> fits from \<open>nat\<close>); a candidate whose
  outermost slot has a written type, which the trial equates with the operand's type
  (\<open>?vfs n\<close>: \<open>\<lambda>a::int. pint a\<close> does not fit, \<open>on_real\<close> does); heads with the entries \<open>-\<close>
  (\<open>?vfc n\<close>: \<open>pmi\<close> does not fit, \<open>ppl\<close> does) and \<open>+\<close> (\<open>bsel (?vfd n)\<close>: at \<open>bsel\<close>'s operand,
  which forbids coercions, \<open>ppl\<close> fits and \<open>pint\<close> does not; \<open>?vfd n\<close> alone: both, the kind's
  report); two nodes of one placeholder whose arguments are a \<open>nat\<close> and an \<open>int\<close>
  (\<open>?vfx n \<and> ?vfx i\<close>: \<open>pnat\<close> fits neither node, as it fails at the \<open>int\<close> one, and \<open>on_real\<close>
  fits both), and two whose arguments are a \<open>nat\<close> and a \<open>real\<close> (\<open>?vfa n \<and> ?vfa r\<close>: \<open>pint\<close>,
  which fits \<open>?vfa n\<close> alone, fails at \<open>r\<close>, so nothing fits and the text ends in the kind's
  report); the example of 11.4 (\<open>vrelb 0 i\<close>: at the examination both
  candidates fit, and \<open>pnr\<close> stops fitting when a later choice step sets \<open>0 :: int\<close>; the node is not
  examined for it again, and the text ends in the kind's report).  With the coercions off, and in
  the attempt of 7.1, \<open>fits\<close> is unification (\<^verbatim>\<open>readings_t11_args.txt\<close>).  A candidate holding a
  variable of the text whose type the state fixes, read with \<open>inst\<close>: round 8's text for \<open>\<preceq>\<close>, with
  \<open>w\<close> a \<open>bool\<close> (only \<open>le2 O2\<close> fits) and, as in round 8, a \<open>complex\<close> (both fit, the kind's
  report; MLML \<open>stage3/fits_review/REREVIEW_JUDGE.md\<close> G4).  The texts of the re-review's G1
  (\<open>?vpc\<close>), IMPL-3 (\<open>?vc\<close>) and G2 (\<open>?vpn\<close>), each in both orders: the var kind keeps the condition
  of 11.2 on when a decision may rest on \<open>fits\<close> (D-F1), and every one ends in its report, so that
  neither the order (P4, T3) nor an unrelated term that needs a coercion (P5) changes it.\<close>

ML_val \<open>
T11_Setup.with_probe (fn ctxt =>
Prototype_Readings.compare_all ctxt "readings_t11.txt"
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
  \<open>tsel (str2 (vmul a1 b1)) a1 = r \<and> sqrt k0 = 0\<close>,
  \<open>?vone = Gn \<and> sqrt k0 = 0\<close>,
  \<open>dot_px p = n\<close>,
  \<open>(\<lambda>t. ldot_xpos t) (mk k) = i\<close>,
  \<open>vmul G K = G\<close>,
  \<open>at_mon H w \<and> prd (dot_f H) \<and> sqrt k0 = 0\<close>,
  \<open>dot_mem fs (\<lambda>n::nat. n)\<close>,
  \<open>bsel (dot_mem xs r)\<close>,
  \<open>prd (dot_f (if b then G else M))\<close>,
  \<open>tsel0 (str2 (tsel1 (str3 (px p)) (dot_f H))) r = r \<and> at_mon H w \<and> sqrt k0 = 0\<close>,
  \<open>on_real (pdot pl p)\<close>,
  \<open>?vfa n\<close>,
  \<open>?vfb n\<close>,
  \<open>?vfa r\<close>,
  \<open>vrela u n\<close>,
  \<open>?vfs n\<close>,
  \<open>?vfc n\<close>,
  \<open>bsel (?vfd n)\<close>,
  \<open>?vfd n\<close>,
  \<open>?vfx n \<and> ?vfx i\<close>,
  \<open>?vfa n \<and> ?vfa r\<close>,
  \<open>vrelb 0 i\<close>,
  \<open>w \<in> car1 (wtag1 O1) \<and> w \<and> v \<in> car2 (wtag2 O2) \<and> on_real v \<and> vle n k0\<close>,
  \<open>w \<in> car1 (wtag1 O1) \<and> on_complex w \<and> v \<in> car2 (wtag2 O2) \<and> on_real v \<and> vle n k0\<close>,
  \<open>c = k0 \<and> ?vpc x\<close>,
  \<open>?vpc x \<and> c = k0\<close>,
  \<open>?vc n \<and> fP y3\<close>,
  \<open>fP y3 \<and> ?vc n\<close>,
  \<open>?vpn r\<close>,
  \<open>?vpn r \<and> on_real k0\<close>]) (Config.put T11_Kinds.e2_active true \<^context>)
\<close>

text \<open>The interface of 11.2 to 11.4 as the draft \<^verbatim>\<open>lookup_design/DESIGN.md\<close> states it:
  \<^item> a decided term has no loose bound variable: a bound variable of the surrounding text that a
    decision needs is an argument of the node (\<open>lvl\<close>, decided to \<open>\<lambda>a b. ladd a b\<close>);
  \<^item> in \<open>args ()\<close> every bound variable of the surrounding text is an index at the node's place
    (the key \<open>str3 (px (Bound 1))\<close> of the term kind, under \<open>\<forall>p. \<forall>m\<close>, and under \<open>\<forall>p\<close> and the
    binder of the decided term of \<open>ftb\<close>, \<open>\<lambda>a. \<forall>z. okp (tsel1 (str3 (px a)) z)\<close>);
  \<^item> a written parameter in a decided term, and in the argument of \<open>inst\<close>, is read through the
    table of the preparation (\<open>wpick\<close> after \<open>wtag\<close>; \<open>?'w\<close> on \<open>pw\<close> in both terms of \<open>cwa\<close> and
    \<open>cwn\<close>, which the batch does not have); a node is examined again when an answer of \<open>inst\<close>
    changes (\<open>wpick\<close> before the tag's type is known);
  \<^item> a constant of a decided term gets a new instance of its declared type, equated with the type
    written on it (\<open>fzero\<close>: \<open>0\<close> at a written parameter of the empty sort keeps the sort \<open>zero\<close>,
    which \<open>bool\<close> and \<open>big\<close> do not have);
  \<^item> a head that a kind recognizes in a decided term is a node there, with the decided node's
    arguments in place (\<open>fpx\<close>, \<open>fts\<close>, \<open>fts3\<close>), numbered after the decided node and before the
    next node of the batch (\<open>fmem\<close>: the kind's report names its node first), and its decision marks
    the nearest undecided node past the decided ones (\<open>tsel0 (str2 (fpx p))\<close>, \<open>fts3 (fpx p)\<close>);
  \<^item> a schematic-variable head has one decision, which all its nodes take at once, those found in
    decided terms too (\<open>?vsq\<close>, \<open>fsq\<close>);
  \<^item> its decided term is read once, and its nodes share that reading, each with its own
    arguments: a constant or a slot without a type in it is the same in every copy (\<open>?vz\<close>: the
    bound variables \<open>z\<close> of the two copies have one type, and where one argument is a \<open>nat\<close> and
    the other a \<open>real\<close>, the first \<open>okp\<close> is used at \<open>real\<close> in both copies), and so is an
    outermost slot without a type (\<open>?vi\<close>, decided to \<open>\<lambda>x. x\<close>: \<open>x2\<close> and \<open>y2\<close> have one type); a
    node found in it is a node in each copy (\<open>?vf\<close>), with its head at one instance in all of
    them (\<open>?vu\<close>, decided to \<open>\<lambda>x. fon x\<close>, \<open>fon\<close> to \<open>\<lambda>a. of_nat (pn a)\<close>: the copies' results have
    one type, and in \<open>?vu n = k0 \<and> ?vu n = r\<close> the second is coerced); nodes with different
    numbers of arguments share it (\<open>?vsw\<close>, decided to \<open>\<lambda>a c. ladd c a\<close>: the copy with one
    argument keeps the abstraction over \<open>c\<close>);
  \<^item> the \<open>coercion_args\<close> entry of a constant of a decided term governs only the place where an
    argument lands, never the argument's inside (\<open>cbs\<close>, decided to \<open>bsel\<close>, whose operand forbids
    coercions: read alone (T4) as in a batch with an unrelated term, and with the coercions off
    (P2); under \<open>bsel\<close>);
  \<^item> a schematic-variable head is no variable, and a type slot of a decided term is a variable's
    type (\<open>vmul\<close> with \<open>THE\<close>; \<open>fall\<close>; \<open>fsl\<close>, whose slot \<open>w\<close> takes the type of its binder's
    range, \<open>int\<close>, by its first use, and \<open>okp\<close> is used at \<open>int\<close>; \<open>fred\<close>, whose slot \<open>w\<close>
    is under an operand that forbids coercions);
  \<^item> stage 0 and the attempt of 7.1 walk the decided application (round 10's probes 1 and 6:
    \<open>cwa\<close> and \<open>cwn\<close>, \<open>capp2\<close>);
  \<^item> the key of the memo holds the answers of \<open>inst\<close> (\<open>fkn x \<and> on_real wpickf\<close>: the attempt's
    final round reads \<open>?'k\<close> as \<open>nat\<close>, which the decision of \<open>fkn\<close> gave it at stage 0; in the
    solver \<open>fkn\<close> is not examined, the type of its argument being in a subtype constraint, and
    the first copy reads \<open>?'k\<close> as a parameter).\<close>

ML_val \<open>
T11_Setup.with_probe (fn ctxt =>
Prototype_Readings.compare_all ctxt "readings_t11_interface.txt"
 [\<open>\<forall>z::nat. pn (lvl k0 z) = z\<close>,
  \<open>\<forall>z::real. on_real (lvl n z)\<close>,
  \<open>\<forall>z::real. \<forall>w::nat. on_real (lvl w z)\<close>,
  \<open>\<forall>p. \<forall>m::nat. tsel1 (str3 (px p)) {m} = r\<close>,
  \<open>\<forall>p. \<forall>m::nat. tsel1 (str3 (px p)) {m} = n\<close>,
  \<open>\<forall>p. ftb p\<close>,
  \<open>wtag s = n \<and> wpick = x\<close>,
  \<open>wpick = x \<and> wtag s = n\<close>,
  \<open>on_real wpick \<and> wtag s = n\<close>,
  \<open>wtag s = i \<and> on_real wpick\<close>,
  \<open>fzero = b\<close>,
  \<open>fzero = r \<and> sqrt k0 = 0\<close>,
  \<open>fzero = y2 \<and> on_big y2\<close>,
  \<open>fpx p = n\<close>,
  \<open>on_real (fpx p)\<close>,
  \<open>on_real (fts p A)\<close>,
  \<open>fts p A = r\<close>,
  \<open>tsel0 (str2 (fpx p)) r = r \<and> sqrt k0 = 0\<close>,
  \<open>fts3 (fpx p) r = r \<and> sqrt k0 = 0\<close>,
  \<open>fts4 (fid (fpxs q)) r = r \<and> sqrt k0 = 0\<close>,
  \<open>?vsq n = k0 \<and> pn (?vsq n) = k0\<close>,
  \<open>?vsq n = k0 \<and> sqrt (?vsq n) = r\<close>,
  \<open>?vsq n = k0 \<and> fsq n = k0\<close>,
  \<open>on_real (fsq n) \<and> ?vsq n = k0\<close>,
  \<open>?vsq n = k0 \<and> on_real (fsq n)\<close>,
  \<open>?vl x2 y2 = z2 \<and> ?vl x2 y2 = w2 \<and> sqrt k0 = 0\<close>,
  \<open>?vz n \<and> ?vz k0\<close>,
  \<open>?vz n \<and> ?vz r\<close>,
  \<open>?vf p = n \<and> ?vf pz = k0\<close>,
  \<open>on_real (?vf p) \<and> ?vf pz = k0\<close>,
  \<open>?vsw n k0 = k0 \<and> ?vsw n = pn\<close>,
  \<open>?vsw n k0 = k0 \<and> ?vsw n = pn \<and> sqrt k0 = 0\<close>,
  \<open>?vu n = c \<and> ?vu n = d\<close>,
  \<open>?vu n = k0 \<and> ?vu n = r\<close>,
  \<open>?vi x2 = z2 \<and> ?vi y2 = w2\<close>,
  \<open>cbs n\<close>,
  \<open>cbs n \<and> sqrt k0 = 0\<close>,
  \<open>bsel (cbs n)\<close>,
  \<open>bsel (cbs n) \<and> sqrt k0 = 0\<close>,
  \<open>fall n \<and> sqrt k0 = 0\<close>,
  \<open>fred\<close>,
  \<open>fsl\<close>,
  \<open>fkn x \<and> on_real wpickf\<close>,
  \<open>on_real (vmul (THE z. pint z) (THE z. pint z))\<close>,
  \<open>cwa k0 \<and> cwn (THE z. on_real z)\<close>,
  \<open>cwn (THE z. on_real z) \<and> cwa k0\<close>,
  \<open>capp2 id on_real\<close>,
  \<open>capp2 id on_real \<and> sqrt k0 = 0\<close>,
  \<open>fvr n\<close>]) \<^context>
\<close>

text \<open>Readings without the properties.  The kind's report names its undecided nodes by number
  (11.2), the node found in the decided term of \<open>fmem\<close> first: the order in which an error lists
  nodes follows walk order, and P4 does not cover it.\<close>

ML_val \<open>
T11_Setup.with_probe (fn ctxt0 =>
Prototype_Readings.check_lines ctxt0 "readings_t11_plain.txt" (fn setting =>
let val ctxt = Config.put Coercion_Inference.coercion_legacy false setting in
  [\<open>fmem xs2 \<and> (\<lambda>t. dot_ih t) ns\<close>, \<open>(\<lambda>t. dot_ih t) ns \<and> fmem xs2\<close>]
  |> maps (fn src =>
    [Input.string_of src, "  " ^ T11_Setup.result \<^context> (T11_Setup.read ctxt src)])
end)) \<^context>
\<close>

text \<open>The whole text of a conflict at stage 0 (coercions off; section 12): plain type inference's,
  with a node written as the user wrote it and an argument of a decided node in its place.  At an
  application with a node in the operator (\<open>dot_px p\<close>), at an argument of a node (\<open>?vmul\<close>), inside
  a decided application (\<open>fts\<close>, decided to \<open>tsel1 (str3 (px a)) b\<close>, a node at whose second argument
  the argument of \<open>fts\<close> conflicts), there with a bound variable as that argument (\<open>B\<close>, a \<open>bool\<close> by
  the conjunct before it); without a node; and a decided term whose type is not the node's, the
  node decided after its type is known (\<open>dot_px x\<close>, free and bound); a type that a decided term
  writes, which does not meet the type there: on a constant (\<open>cwk\<close>, decided to a term that writes
  \<open>on_real\<close> at the written parameter that \<open>wtag\<close> writes on \<open>pint\<close>), on its slot (\<open>cws\<close>, whose
  slot is a \<open>nat\<close>, free and bound; the bound one typed by the conjunct before it, since a type
  written on a binder is met only after the binder's body).\<close>

ML_val \<open>
T11_Setup.with_probe (fn ctxt0 =>
Prototype_Readings.check_lines ctxt0 "readings_t11_errors.txt" (fn setting =>
let
  val ctxt =
    setting |> Config.put Coercion_Inference.coercion_legacy false
    |> Config.put Subtyping.coercion_enabled false;
  fun text src =
    (case T11_Setup.read ctxt src of
      Exn.Exn (ERROR msg) => map (prefix "  ") (split_lines msg)
    | res => ["  " ^ T11_Setup.result ctxt res]);
in
  maps (fn src => Input.string_of src :: text src)
   [\<open>dot_px p = b\<close>, \<open>vmul n b\<close>, \<open>fts p b\<close>, \<open>\<forall>B. B \<and> fts p B\<close>, \<open>n = b\<close>,
    \<open>dot_px x = b \<and> x = p\<close>, \<open>\<forall>x. dot_px x = b \<and> x = p\<close>, \<open>wtag pint i \<and> cwk b\<close>, \<open>cws r\<close>,
    \<open>\<forall>x. on_real x \<and> cws x\<close>]
end)) \<^context>
\<close>

text \<open>The whole text of an error of the engine (section 12) with nodes: a decided term whose type
  is not the node's (\<open>dot_px p\<close>, decided after \<open>b\<close> gave the node its type: \<open>Failed to meet type
  constraint\<close>); the last check (\<open>vmul\<close>, decided by \<open>tsel\<close>'s term before its types are known); a
  clash inside a decided term, shown with the node's arguments (\<open>dot_mem\<close> under \<open>bsel\<close>); a round
  with a decided term; a round with a node in a part (\<open>filter (\<lambda>H. dot_parent H \<noteq> H) Hg\<close>); a
  kind's own report; a place that only a decided node's spine keeps (the payload of \<open>pdot\<close>, which
  its decided term drops); an error found when the copy of a final round is solved (11.5), with
  other nodes in the batch; the operand of a node found in a decided term, under a binder, failing
  when the decision generates it (\<open>fhn\<close>, decided to \<open>hnt\<close> applied to its argument, which \<open>hnt\<close>
  drops: \<open>u\<close> written as the variable of its binder); a type that a decided term writes, which does
  not meet the type there when the decision is applied (the draft's 6.5): on a constant (\<open>cwk\<close>,
  decided after a choice step chose \<open>nat\<close> for the domain of the written parameter that \<open>wtag\<close>
  writes on \<open>on_real\<close>), on its slot (\<open>cws\<close>, free and bound); a decided term whose types nest
  without end (\<open>fxl\<close>, decided to \<open>\<lambda>a. a = [a]\<close>: E6, T12), and one where the place is only in the
  node's application as generated, whose operands the decided term drops (\<open>fxw\<close>).\<close>

ML_val \<open>
T11_Setup.with_probe (fn ctxt =>
Prototype_Readings.compare_errors ctxt "readings_t11_engine_errors.txt"
 [\<open>dot_px p = b\<close>,
  \<open>tsel (str2 (vmul a1 b1)) a1 = r \<and> sqrt k0 = 0\<close>,
  \<open>bsel (dot_mem xs r)\<close>,
  \<open>fzero = y2 \<and> on_big y2\<close>,
  \<open>filter (\<lambda>H. dot_parent H \<noteq> H) Hg = Hg \<and> (0::nat) = Gn\<close>,
  \<open>y1 = ?vpick x1 \<and> y1 = G \<and> y1 = R\<close>,
  \<open>on_real (pdot (sqrt z) p) \<and> on_big z\<close>,
  \<open>fid (tsel0 s r) = r \<and> ?vone = Gn \<and> ?vone = (Gi :: int grp) \<and> sqrt k0 = 0\<close>,
  \<open>\<forall>u. fhn u \<and> u = b\<close>,
  \<open>wtag on_real n \<and> cwk (THE z. on_real z)\<close>,
  \<open>cws r\<close>,
  \<open>\<forall>x. on_real x \<and> cws x\<close>,
  \<open>fxl x\<close>,
  \<open>fxw x x\<close>]) \<^context>
\<close>

text \<open>The texts of the inference itself where the kinds report nothing: nodes left undecided by a
  final round, one and two; decisions of a final round that do not fit, one and two (the term
  kind's default \<open>sop_d\<close>, of result \<open>real\<close>, where \<open>b\<close> makes the node's type \<open>bool\<close>).\<close>

ML_val \<open>
T11_Setup.with_probe (fn ctxt =>
Prototype_Readings.compare_errors ctxt "readings_t11_final_errors.txt"
 [\<open>y1 = ?vpick x1 \<and> y1 = G \<and> y1 = R\<close>,
  \<open>y1 = ?vpick x1 \<and> y1 = G \<and> y1 = R \<and> y2 = ?vpick x2 \<and> y2 = G \<and> y2 = R\<close>,
  \<open>tsel (str2 (vmul a1 b1)) a1 = b\<close>,
  \<open>tsel (str2 (vmul a1 b1)) a1 = b \<and> tsel (str2 (vmul a2 b2)) a2 = b\<close>,
  \<open>pn (tsel ?s a)\<close>]) (Config.put T11_Kinds.silent_report true \<^context>)
\<close>

text \<open>Decided terms that drop or copy an argument (plan section 3 item 26), with the coercions off
  (stage 0) and on.  Each argument is read once, where it is written: a dropped argument keeps
  the type its written type and the head's type give it (\<open>pick2\<close>, \<open>hnum\<close>, \<open>egs\<close>; through
  \<open>Refine\<close>, \<open>?vep\<close>); a copied one has one type, and is coerced at each place it lands
  (\<open>fdup\<close>, \<open>fdup2\<close>, \<open>fgx\<close>); a node inside a dropped or copied argument is one node, which the
  learning kind finds in \<open>batch ()\<close> (\<open>ldot_xpos\<close> under \<open>pick2\<close> and \<open>fdup2\<close>).  Under \<open>pick2\<close> at
  stage 0 its learning run still learns nothing, and the kind reports: Isabelle's standard check
  \<open>\<beta>\<close>-reduces each term after type inference (\<^ML>\<open>Proof_Context.expand_abbrevs\<close>), so the
  dropped argument is gone before adhoc overloading resolves \<open>mk\<close> in it.  A decided term that
  puts its argument under a binder of its own: the argument's own bound variables stay where they
  are (\<open>fall\<close>).  A copy that lands in two nodes found in the decided term marks both when a node
  inside it is decided (\<open>ftt\<close>; the counts in \<^verbatim>\<open>readings_t11_counts.txt\<close>).  Under \<open>bsel\<close>, whose
  operand forbids coercions, the inside of the argument has the permission of the node's place
  (\<open>cbs\<close>).  The type a decided term writes on its abstraction is the head's operand type there
  (\<open>pickr\<close>, with and without \<open>Refine\<close> first; with \<open>Refine\<close> first the engine before this
  read it so too, though the decision on it predicted the kind's report).  The forms in which a
  decided term writes types (\<open>fwf\<close>, \<open>fwc\<close>, \<open>fws\<close>; on \<open>r\<close>, which needs no coercion, the audit's (X1)
  compares each with ordinary type inference).  A type constraint that a decided term puts around a
  declared variable is a coercion target whether the text has the variable or not (\<open>fwd\<close>, around
  \<open>n :: nat\<close>).  The heads beside real abbreviations of the same terms: the abbreviation coerces an
  operand at its own operand, the engine at each place it lands.  Then the texts of \<open>fits\<close> (as in
  \<^verbatim>\<open>readings_t11.txt\<close>): with the coercions off, and in the attempt of 7.1, \<open>fits\<close> is
  unification, so that where no candidate unifies it answers no, and the text ends in the kind's
  report.  Last, the negative control of the condition of 11.2 on when a decision may rest on
  \<open>fits\<close> (D-F1; MLML \<open>stage3/fits_review/DECISION_DF1.md\<close> 6): under \<open>t11_fits_first\<close> the var
  kind asks \<open>fits\<close> first and decides where exactly one candidate fits, and the readings depend on
  the order of the text (G1, \<open>?vpc\<close>; IMPL-3, \<open>?vc\<close>; with the coercions off) and on an unrelated
  conjunct that needs a coercion (G2, \<open>?vpn\<close>: P5).  The var kind itself reads each of these texts
  as its report.\<close>

ML_val \<open>
T11_Setup.with_probe (fn ctxt0 =>
Prototype_Readings.check_lines ctxt0 "readings_t11_args.txt" (fn setting =>
let
  val on =
    setting |> Config.put Coercion_Inference.coercion_legacy false
    |> Config.put T11_Kinds.result_active true |> Config.put T11_Kinds.e2_active true;
  val off = Config.put Subtyping.coercion_enabled false on;
  fun line label ctxt src = "  " ^ label ^ T11_Setup.result ctxt (T11_Setup.read ctxt src);
  fun lines src = [Input.string_of src, line "off: " off src, line "on:  " on src];
  val refine = Config.put T11_Kinds.result_refine true on;
  val first = Config.put T11_Kinds.fits_first true;
  fun controls src =
    lines src @ [line "off, fits first: " (first off) src, line "on, fits first:  " (first on) src];
in
  maps lines
   [\<open>pn (pick2 n (x::int)) = n \<and> prd x\<close>,
    \<open>pn (pick2 n ((\<lambda>t. ldot_xpos t) (mk k))) = n\<close>,
    \<open>pn (pick2 n ((\<lambda>t. ldot_xpos t) (mk k))) = n \<and> sqrt k0 = 0\<close>,
    \<open>fdup []\<close>,
    \<open>fdup2 n \<and> sqrt k0 = 0\<close>,
    \<open>fdup2 ((\<lambda>t. ldot_xpos t) (mk k))\<close>,
    \<open>\<forall>y::nat. fall (fid y)\<close>,
    \<open>\<forall>w::pt. fall (dot_px w)\<close>,
    \<open>hnum x \<and> okp x\<close>,
    \<open>hnum x \<and> x = b\<close>,
    \<open>ftt (dot_px pz) \<and> pz = p\<close>,
    \<open>ftt (dot_px pz) \<and> pz = p \<and> sqrt k0 = 0\<close>,
    \<open>cbs (on_real n)\<close>,
    \<open>egs Kx = {n} \<and> prd Kx\<close>,
    \<open>?vep Kx = {n} \<and> prd Kx\<close>,
    \<open>G2 = pickr Kf \<and> ggrp G2\<close>,
    \<open>fwf n\<close>,
    \<open>fwc n\<close>,
    \<open>fws n\<close>,
    \<open>fwf r\<close>,
    \<open>fwc r\<close>,
    \<open>fws r\<close>,
    \<open>fwd r\<close>,
    \<open>fwd r \<and> n = k0\<close>,
    \<open>pn (pick2c n (x::int)) = n \<and> prd x\<close>,
    \<open>fdupc []\<close>,
    \<open>fdup2c n \<and> sqrt k0 = 0\<close>,
    \<open>fgx n\<close>,
    \<open>gxc n\<close>,
    \<open>cbsc (on_real n)\<close>] @
  [Input.string_of \<open>G2 = pickr Kf \<and> ggrp G2\<close>,
   line "off, Refine first: " (Config.put Subtyping.coercion_enabled false refine)
     \<open>G2 = pickr Kf \<and> ggrp G2\<close>,
   line "on, Refine first:  " refine \<open>G2 = pickr Kf \<and> ggrp G2\<close>] @
  maps lines
   [\<open>?vfa n\<close>,
    \<open>?vfb n\<close>,
    \<open>?vfa r\<close>,
    \<open>vrela u n\<close>,
    \<open>?vfs n\<close>,
    \<open>?vfc n\<close>,
    \<open>bsel (?vfd n)\<close>,
    \<open>?vfd n\<close>,
    \<open>?vfx n \<and> ?vfx i\<close>,
    \<open>?vfa n \<and> ?vfa r\<close>,
    \<open>vrelb 0 i\<close>,
    \<open>w \<in> car1 (wtag1 O1) \<and> w \<and> v \<in> car2 (wtag2 O2) \<and> on_real v \<and> vle n k0\<close>,
    \<open>w \<in> car1 (wtag1 O1) \<and> on_complex w \<and> v \<in> car2 (wtag2 O2) \<and> on_real v \<and> vle n k0\<close>] @
  maps controls
   [\<open>c = k0 \<and> ?vpc x\<close>,
    \<open>?vpc x \<and> c = k0\<close>,
    \<open>?vc n \<and> fP y3\<close>,
    \<open>fP y3 \<and> ?vc n\<close>,
    \<open>?vpn r\<close>,
    \<open>?vpn r \<and> on_real k0\<close>]
end)) \<^context>
\<close>

text \<open>The binders that a kind's report is given with each node (plan section 1 item 49; MLML
  \<open>stage3/report_binders/DECISION.md\<close>), shown under \<open>t11_report_binders\<close>: the node with the
  binders in place of its bound variables, then the binders, innermost first.  Two binders, one an
  argument and one not (\<open>?vfb k\<close>: the order, and \<open>Bound i\<close> is binder \<open>i\<close>); two binders of one
  name, given as written, not made unique; a binder whose type the inference binds after the node
  is examined (\<open>v = i\<close>), read as the node's type is, in both orders; a node found in a decided
  term under that term's abstraction (\<open>fbv\<close>: the name the kind wrote, then the binder of the
  text).  With the coercions off the kind reports at stage 0, with them on in the solver's final
  round, on its copy.\<close>

ML_val \<open>
T11_Setup.with_probe (fn ctxt0 =>
Prototype_Readings.check_lines (Config.put T11_Kinds.report_binders true ctxt0)
  "readings_t11_binders.txt" (fn setting =>
let
  val on = Config.put Coercion_Inference.coercion_legacy false setting;
  val off = Config.put Subtyping.coercion_enabled false on;
  fun line label ctxt src = "  " ^ label ^ T11_Setup.result ctxt (T11_Setup.read ctxt src);
  fun lines src = [Input.string_of src, line "off: " off src, line "on:  " on src];
in
  maps lines
   [\<open>\<forall>k::nat. \<forall>z::int. ?vfb k\<close>,
    \<open>\<forall>x::int. \<forall>x::nat. ?vfb x\<close>,
    \<open>\<forall>v. \<forall>m::nat. ?vfb m \<and> v = i\<close>,
    \<open>\<forall>v. \<forall>m::nat. v = i \<and> ?vfb m\<close>,
    \<open>\<forall>z::int. fbv z\<close>]
end)) \<^context>
\<close>

text \<open>A check before the engine that gives a position's parameter a type (plan section 0,
  section 1 item 50): under \<open>t11_retype\<close>, the first occurrence of \<open>card\<close> loses its position
  constraint and the \<open>TYPE\<close> term of that position gets a function type.  The other positions
  stay positions, so each text reads as without the check, and the solver's counts are the same but
  for the limit on created parameters (7.4), which grows with the rewritten \<open>TYPE\<close> term.  Texts
  that need the solver, with a variable typed by its first use and a binder typed by its context;
  each in both orders, the occurrence before the other positions and after them (P4); and two
  texts read together, the occurrence in the first (P5).\<close>

ML_val \<open>
T11_Setup.with_probe (fn ctxt0 =>
Prototype_Readings.check_lines ctxt0 "readings_t11_positions.txt" (fn setting =>
let
  val plain = Config.put Coercion_Inference.coercion_legacy false setting;
  val retyped = Config.put T11_Kinds.retype_active true plain;
  fun result ctxt srcs =
    Prototype_Readings.string_of_result (Prototype_Readings.show_terms ctxt)
      (Exn.result (fn () => Syntax.read_terms ctxt (map Syntax.implode_input srcs)) ());
  (*on the batch that Syntax.check_terms makes, the check applied to it as at stage -200*)
  fun counts ctxt srcs =
    let
      val batch =
        T11_Setup.batch_terms plain (map (Syntax.parse_term plain o Syntax.implode_input) srcs);
      val batch' =
        (case T11_Kinds.retype \<^const_name>\<open>card\<close> batch ctxt of
          SOME (us, _) => us
        | NONE => batch);
    in
      commas (map (fn (name, n) => string_of_int n ^ " " ^ name)
        (Coercion_Inference.infer_counts plain batch'))
    end;
  fun lines srcs =
   [space_implode "  ||  " (map Input.string_of srcs),
    "  without the check: " ^ result plain srcs,
    "  with the check:    " ^ result retyped srcs,
    "  counts without: " ^ counts plain srcs,
    "  counts with:    " ^ counts retyped srcs];
in
  maps lines
   [[\<open>x \<le> card A \<and> sqrt x = 2\<close>],
    [\<open>sqrt x = 2 \<and> x \<le> card A\<close>],
    [\<open>card A = n \<and> (\<Sum>j<n. sqrt j) \<le> n\<close>],
    [\<open>(\<Sum>j<n. sqrt j) \<le> n \<and> card A = n\<close>],
    [\<open>x \<le> card A \<and> sqrt x = 2\<close>, \<open>(\<Sum>j<n. sqrt j) \<le> n\<close>]]
end)) \<^context>
\<close>

text \<open>The audit of R1 (11.8; the draft's 4.5, by \<^file>\<open>prototype_audit.ML\<close>): every text above with
  nodes, with both solvers and in both orders of its conjuncts.  Check 1: a text that the solver
  reads is read as E(C) relative to the choices made before the decisions, solved from scratch.
  Check 2: where the solver runs (it reads the text or ends in its error), plain E(C), read by the
  engine, is recorded, and where it differs from the reading the case of the draft's 6.4 or 6.5
  is named (a text that the attempt reads is covered by (X1)).  Check 3: (X1) at stage 0 and in
  the attempt of 7.1, and (X2) at -100, against ordinary type inference of E(C), written unreduced
  (its redexes contracted afterwards).  Check 4: the texts that need a coercion and use a written
  parameter, a bound variable of the surrounding text in the arguments of a node (\<open>lvl\<close>,
  \<open>str3\<close>), a type
  written on a constant, a variable that only a decided term brings in (\<open>fvr\<close>), a constraint
  around a declared variable (\<open>fwd\<close>) or nodes that share the reading of their schematic-variable
  head (\<open>?vz\<close>, \<open>?vf\<close>, \<open>?vsw\<close>, \<open>?vu\<close>) have their reading written by hand.  The result kind is
  active here (\<open>pickr\<close>: a type a decided term writes on its abstraction, 11.4).  A text whose
  error comes while a node is undecided has no plain E(C) where no kind decides that node
  (\<open>dot_ih\<close> on \<open>nat list\<close>, \<open>?vmul\<close> and \<open>?vpick\<close> on untyped arguments, \<open>dot_mem\<close> found in
  \<open>fmem xs2\<close>); where the kind would decide it (\<open>dot_parent\<close>, whose final round the error comes
  before), E(C) is written by hand.  The readings here are those of the check at -100, before
  stage 0 (adhoc overloading leaves \<open>mk\<close> unresolved).  The texts of \<open>fits\<close>, where the var kind
  or the e2 kind asks it, are here too; where plain E(C) differs, the case is first use or an
  untyped operand (\<open>vrela u n\<close>: \<open>u\<close> is set under the node's operand type \<open>nat\<close> before the
  decision, as in the probe of MLML \<open>concept_D_open_items_2026-12-15/fit_timing\<close>, row P).\<close>

ML_val \<open>
let
  val cwa = "(okp k0 \<longrightarrow> pw undefined on_real)";
  val cwn = "(okp (THE z. on_real z) \<longrightarrow> pw (real_of_int cin) on_real)";
in
T11_Setup.with_probe (fn ctxt =>
Prototype_Audit.audit ctxt
 {batch = T11_Setup.batch_term,
  hand =
   [("filter (\<lambda>H. dot_parent H \<noteq> H) Hg = Hg \<and> (0::nat) = Gn",
      "filter (\<lambda>H. parent H \<noteq> H) Hg = Hg \<and> (0::nat) = Gn"),
    ("filter (\<lambda>H. dot_parent H \<noteq> H) Hg = Hg \<and> (0::nat) = Gn (mirrored)",
      "Gn = (0::nat) \<and> Hg = filter (\<lambda>H. H \<noteq> parent H) Hg")],
  cases =
    map (rpair "6.5: the last check rejects a decision")
      ["tsel (str2 (vmul a1 b1)) a1 = r \<and> sqrt k0 = 0",
       "tsel (str2 (vmul a1 b1)) a1 = r \<and> sqrt k0 = 0 (mirrored)"] @
    map (rpair ("6.4: a choice from above sets ?'w to real before the last decision, which " ^
        "adds the lower bound int through the written parameter ?'w"))
      ["cwa k0 \<and> cwn (THE z. on_real z)", "cwa k0 \<and> cwn (THE z. on_real z) (mirrored)",
       "cwn (THE z. on_real z) \<and> cwa k0", "cwn (THE z. on_real z) \<and> cwa k0 (mirrored)"] @
    map (rpair ("6.4: a choice from above sets the instance of id before the decision, which " ^
        "adds the lower bound int through the domain of fun"))
      ["capp2 id on_real", "capp2 id on_real \<and> sqrt k0 = 0",
       "capp2 id on_real \<and> sqrt k0 = 0 (mirrored)"] @
    [("vrela u n",
      "6.4: the node's own constraint at its operand sets the untyped u under the operand " ^
        "type nat before the decision; plain E(C) sets it under the candidate's real"),
     ("w \<in> car1 (wtag1 O1) \<and> w \<and> v \<in> car2 (wtag2 O2) \<and> on_real v \<and> vle n k0 (mirrored)",
      "6.4: C0 took v :: real from on_real v before the decision; in plain E(C) the decided " ^
        "le2 O2 n k0 comes first, and C0 takes O2 :: nat ord2 from it")],
  expected =
   [("\<forall>z::real. on_real (lvl n z)", "\<forall>z::real. on_real (ladd (real n) z)"),
    ("\<forall>z::real. \<forall>w::nat. on_real (lvl w z)",
      "\<forall>(z::real) (w::nat). on_real (ladd (real w) z)"),
    ("\<forall>p. \<forall>m::nat. tsel1 (str3 (px p)) {m} = n",
      "\<forall>p (m::nat). sop1 (str3 (px p)) {m} = real n"),
    ("\<forall>p. \<forall>m::nat. tsel1 (str3 (px p)) {m} = n (mirrored)",
      "\<forall>p (m::nat). real n = sop1 (str3 (px p)) {m}"),
    ("on_real wpick \<and> wtag s = n", "on_real (real pkn) \<and> s = n"),
    ("on_real wpick \<and> wtag s = n (mirrored)", "n = s \<and> on_real (real pkn)"),
    ("wtag s = i \<and> on_real wpick", "s = i \<and> on_real (real_of_int pki)"),
    ("wtag s = i \<and> on_real wpick (mirrored)", "on_real (real_of_int pki) \<and> i = s"),
    ("fkn x \<and> on_real wpickf", "(okp x \<longrightarrow> okp pkn) \<and> on_real (real pkn)"),
    ("fkn x \<and> on_real wpickf (mirrored)",
      "on_real (real pkn) \<and> (okp x \<longrightarrow> okp pkn)"),
    ("cwa k0 \<and> cwn (THE z. on_real z)",
      cwa ^ " \<and> " ^ cwn),
    ("cwa k0 \<and> cwn (THE z. on_real z) (mirrored)",
      cwn ^ " \<and> " ^ cwa),
    ("cwn (THE z. on_real z) \<and> cwa k0",
      cwn ^ " \<and> " ^ cwa),
    ("cwn (THE z. on_real z) \<and> cwa k0 (mirrored)",
      cwa ^ " \<and> " ^ cwn),
    ("fzero = r \<and> sqrt k0 = 0", "0 = r \<and> sqrt (real k0) = 0"),
    ("fzero = r \<and> sqrt k0 = 0 (mirrored)", "0 = sqrt (real k0) \<and> r = 0"),
    ("fvr n", "on_real (ladd (real n) r)"),
    ("?vz n \<and> ?vz r",
      "(okp (real n) \<longrightarrow> (\<forall>z::'b. okp z)) \<and> " ^
        "(okp r \<longrightarrow> (\<forall>z::'b. okp z))"),
    ("?vz n \<and> ?vz r (mirrored)",
      "(okp r \<longrightarrow> (\<forall>z::'b. okp z)) \<and> " ^
        "(okp (real n) \<longrightarrow> (\<forall>z::'b. okp z))"),
    ("on_real (?vf p) \<and> ?vf pz = k0", "on_real (real (px p)) \<and> px pz = k0"),
    ("on_real (?vf p) \<and> ?vf pz = k0 (mirrored)",
      "k0 = px pz \<and> on_real (real (px p))"),
    ("?vsw n k0 = k0 \<and> ?vsw n = pn \<and> sqrt k0 = 0",
      "ladd k0 n = k0 \<and> (\<lambda>c. ladd c n) = pn \<and> sqrt (real k0) = 0"),
    ("?vsw n k0 = k0 \<and> ?vsw n = pn \<and> sqrt k0 = 0 (mirrored)",
      "(0 = sqrt (real k0) \<and> pn = (\<lambda>c. ladd c n)) \<and> k0 = ladd k0 n"),
    ("?vu n = k0 \<and> ?vu n = r", "of_nat (pn n) = k0 \<and> real (of_nat (pn n)) = r"),
    ("?vu n = k0 \<and> ?vu n = r (mirrored)",
      "r = real (of_nat (pn n)) \<and> k0 = of_nat (pn n)"),
    ("fwd r", "okp (ladd r (real n))"),
    ("fwd r \<and> n = k0", "okp (ladd r (real n)) \<and> n = k0"),
    ("fwd r \<and> n = k0 (mirrored)", "k0 = n \<and> okp (ladd r (real n))"),
    ("vrela u n", "real u \<le> real n"),
    ("w \<in> car1 (wtag1 O1) \<and> w \<and> v \<in> car2 (wtag2 O2) \<and> on_real v \<and> vle n k0",
      "w \<in> car1 O1 \<and> w \<and> v \<in> car2 O2 \<and> on_real v \<and> le2 O2 (real n) (real k0)"),
    ("w \<in> car1 (wtag1 O1) \<and> w \<and> v \<in> car2 (wtag2 O2) \<and> on_real v \<and> vle n k0 (mirrored)",
      "(((le2 O2 (real n) (real k0) \<and> on_real v) \<and> v \<in> car2 O2) \<and> w) \<and> w \<in> car1 O1")]}
  "readings_t11_audit.txt"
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
  \<open>tsel (str2 (vmul a1 b1)) a1 = r \<and> sqrt k0 = 0\<close>,
  \<open>?vone = Gn \<and> sqrt k0 = 0\<close>,
  \<open>dot_px p = n\<close>,
  \<open>(\<lambda>t. ldot_xpos t) (mk k) = i\<close>,
  \<open>vmul G K = G\<close>,
  \<open>at_mon H w \<and> prd (dot_f H) \<and> sqrt k0 = 0\<close>,
  \<open>dot_mem fs (\<lambda>n::nat. n)\<close>,
  \<open>bsel (dot_mem xs r)\<close>,
  \<open>prd (dot_f (if b then G else M))\<close>,
  \<open>tsel0 (str2 (tsel1 (str3 (px p)) (dot_f H))) r = r \<and> at_mon H w \<and> sqrt k0 = 0\<close>,
  \<open>on_real (pdot pl p)\<close>,
  \<open>\<forall>z::nat. pn (lvl k0 z) = z\<close>,
  \<open>\<forall>z::real. on_real (lvl n z)\<close>,
  \<open>\<forall>z::real. \<forall>w::nat. on_real (lvl w z)\<close>,
  \<open>\<forall>p. \<forall>m::nat. tsel1 (str3 (px p)) {m} = r\<close>,
  \<open>\<forall>p. \<forall>m::nat. tsel1 (str3 (px p)) {m} = n\<close>,
  \<open>\<forall>p. ftb p\<close>,
  \<open>wtag s = n \<and> wpick = x\<close>,
  \<open>wpick = x \<and> wtag s = n\<close>,
  \<open>on_real wpick \<and> wtag s = n\<close>,
  \<open>wtag s = i \<and> on_real wpick\<close>,
  \<open>fzero = b\<close>,
  \<open>fzero = r \<and> sqrt k0 = 0\<close>,
  \<open>fzero = y2 \<and> on_big y2\<close>,
  \<open>fpx p = n\<close>,
  \<open>on_real (fpx p)\<close>,
  \<open>on_real (fts p A)\<close>,
  \<open>fts p A = r\<close>,
  \<open>tsel0 (str2 (fpx p)) r = r \<and> sqrt k0 = 0\<close>,
  \<open>fts3 (fpx p) r = r \<and> sqrt k0 = 0\<close>,
  \<open>fts4 (fid (fpxs q)) r = r \<and> sqrt k0 = 0\<close>,
  \<open>?vsq n = k0 \<and> pn (?vsq n) = k0\<close>,
  \<open>?vsq n = k0 \<and> sqrt (?vsq n) = r\<close>,
  \<open>?vsq n = k0 \<and> fsq n = k0\<close>,
  \<open>on_real (fsq n) \<and> ?vsq n = k0\<close>,
  \<open>?vsq n = k0 \<and> on_real (fsq n)\<close>,
  \<open>?vl x2 y2 = z2 \<and> ?vl x2 y2 = w2 \<and> sqrt k0 = 0\<close>,
  \<open>?vz n \<and> ?vz k0\<close>,
  \<open>?vz n \<and> ?vz r\<close>,
  \<open>?vf p = n \<and> ?vf pz = k0\<close>,
  \<open>on_real (?vf p) \<and> ?vf pz = k0\<close>,
  \<open>?vsw n k0 = k0 \<and> ?vsw n = pn\<close>,
  \<open>?vsw n k0 = k0 \<and> ?vsw n = pn \<and> sqrt k0 = 0\<close>,
  \<open>?vu n = c \<and> ?vu n = d\<close>,
  \<open>?vu n = k0 \<and> ?vu n = r\<close>,
  \<open>?vi x2 = z2 \<and> ?vi y2 = w2\<close>,
  \<open>cbs n\<close>,
  \<open>cbs n \<and> sqrt k0 = 0\<close>,
  \<open>bsel (cbs n)\<close>,
  \<open>bsel (cbs n) \<and> sqrt k0 = 0\<close>,
  \<open>fall n \<and> sqrt k0 = 0\<close>,
  \<open>fred\<close>,
  \<open>fsl\<close>,
  \<open>fkn x \<and> on_real wpickf\<close>,
  \<open>on_real (vmul (THE z. pint z) (THE z. pint z))\<close>,
  \<open>cwa k0 \<and> cwn (THE z. on_real z)\<close>,
  \<open>cwn (THE z. on_real z) \<and> cwa k0\<close>,
  \<open>capp2 id on_real\<close>,
  \<open>capp2 id on_real \<and> sqrt k0 = 0\<close>,
  \<open>fvr n\<close>,
  \<open>filter (\<lambda>H. dot_parent H \<noteq> H) Hg = Hg \<and> (0::nat) = Gn\<close>,
  \<open>fmem xs2 \<and> (\<lambda>t. dot_ih t) ns\<close>,
  \<open>(\<lambda>t. dot_ih t) ns \<and> fmem xs2\<close>,
  \<open>pn (pick2 n (x::int)) = n \<and> prd x\<close>,
  \<open>pn (pick2 n ((\<lambda>t. ldot_xpos t) (mk k))) = n\<close>,
  \<open>pn (pick2 n ((\<lambda>t. ldot_xpos t) (mk k))) = n \<and> sqrt k0 = 0\<close>,
  \<open>fdup []\<close>,
  \<open>fdup2 n \<and> sqrt k0 = 0\<close>,
  \<open>fdup2 ((\<lambda>t. ldot_xpos t) (mk k))\<close>,
  \<open>\<forall>y::nat. fall (fid y)\<close>,
  \<open>\<forall>w::pt. fall (dot_px w)\<close>,
  \<open>hnum x \<and> okp x\<close>,
  \<open>hnum x \<and> x = b\<close>,
  \<open>ftt (dot_px pz) \<and> pz = p\<close>,
  \<open>ftt (dot_px pz) \<and> pz = p \<and> sqrt k0 = 0\<close>,
  \<open>cbs (on_real n)\<close>,
  \<open>egs Kx = {n} \<and> prd Kx\<close>,
  \<open>?vep Kx = {n} \<and> prd Kx\<close>,
  \<open>fwf n\<close>,
  \<open>fwc n\<close>,
  \<open>fws n\<close>,
  \<open>fwf r\<close>,
  \<open>fwc r\<close>,
  \<open>fws r\<close>,
  \<open>fwd r\<close>,
  \<open>fwd r \<and> n = k0\<close>,
  \<open>G2 = pickr Kf \<and> ggrp G2\<close>,
  \<open>pxa xs9 \<and> pxb ys9 \<and> xs9 @ ys9 = zs9\<close>,
  \<open>pxa xs9 \<and> pxb ys9 \<and> xs9 = ys9\<close>,
  \<open>pfz z9 \<and> sqrt z9 = 0 \<and> xs9 @ ys9 = zs9\<close>,
  \<open>bsel (fdup2 x9) \<and> bsel (fhn y9) \<and> x9 = y9\<close>,
  \<open>pxa (xs9::int list) \<and> pxb (ys9::nat list) \<and> xs9 @ ys9 = zs9\<close>,
  \<open>bsel (fdup2 (x9::real)) \<and> bsel (fhn (y9::nat)) \<and> x9 = y9\<close>,
  \<open>?vfa n\<close>,
  \<open>?vfb n\<close>,
  \<open>?vfa r\<close>,
  \<open>vrela u n\<close>,
  \<open>?vfs n\<close>,
  \<open>?vfc n\<close>,
  \<open>bsel (?vfd n)\<close>,
  \<open>?vfd n\<close>,
  \<open>?vfx n \<and> ?vfx i\<close>,
  \<open>?vfa n \<and> ?vfa r\<close>,
  \<open>vrelb 0 i\<close>,
  \<open>w \<in> car1 (wtag1 O1) \<and> w \<and> v \<in> car2 (wtag2 O2) \<and> on_real v \<and> vle n k0\<close>,
  \<open>w \<in> car1 (wtag1 O1) \<and> on_complex w \<and> v \<in> car2 (wtag2 O2) \<and> on_real v \<and> vle n k0\<close>])
  (\<^context> |> Config.put T11_Kinds.result_active true |> Config.put T11_Kinds.e2_active true)
end
\<close>

text \<open>Negative controls.  Of check 3: \<open>cref x\<close> (kind \<open>refine_then\<close>) breaks the guarantee of 11.2 on the
  typing of the decided application, and (X2) fails: its reading puts a coercion where ordinary
  type inference reads E(C) without one (the draft's 6.3, point 5).  Of the condition of 11.2 on when
  a decision may rest on \<open>fits\<close> (D-F1): under \<open>t11_fits_first\<close> the var kind asks \<open>fits\<close> first,
  and the readings depend on the order: \<open>c = k0 \<and> ?vpc x\<close> is read by the attempt, its mirror ends
  in the kind's report; \<open>?vc n \<and> fP y3\<close> is read by the solver, its mirror by the attempt, and with
  the coercions off only the mirror reads.  \<open>?vpn r\<close> is read by the attempt, and
  \<open>?vpn r \<and> on_real k0\<close> ends in the kind's report, where at \<open>-100\<close> both candidates fit (P5).
  The readings with the coercions off are in \<^verbatim>\<open>readings_t11_args.txt\<close>.\<close>

ML_val \<open>
T11_Setup.with_probe (fn ctxt =>
Prototype_Audit.controls ctxt
 {batch = T11_Setup.batch_term, hand = [], expected = [],
  cases =
   [("cref x",
      "the stand-in breaks the guarantee of 11.2 on the typing of the decided application")]}
  "readings_t11_audit_controls.txt"
  [\<open>cref x\<close>, \<open>c = k0 \<and> ?vpc x\<close>, \<open>?vc n \<and> fP y3\<close>, \<open>?vpn r\<close>, \<open>?vpn r \<and> on_real k0\<close>])
  (\<^context> |> Config.put T11_Kinds.controls_active true |> Config.put T11_Kinds.fits_first true)
\<close>

text \<open>Exceptions that leave \<open>fits\<close>, which every T11 kind notes by name and raises again
  (\<open>T11_Kinds.recording\<close>; 13.5).  T12: E6 inside a trial of \<open>fits\<close> ends the inference in E6 (7.4).
  Under \<open>t11_probe_fits\<close> the trial of the fixed kind's decision of \<open>fxl x\<close>, \<open>x = [x]\<close>, meets the
  guard (its clash leaves \<open>fits\<close>) under every setting; its whole text is the same without the
  switch, where the decision meets it (\<^verbatim>\<open>readings_t11_engine_errors.txt\<close>).  T14 (d): the solver
  \<open>auto\<close> hands over to the incremental solver inside a trial of \<open>fits\<close> (\<open>?vfa n\<close>, where the var
  kind asks it: \<open>OVER_BUDGET\<close> leaves \<open>fits\<close>) and reads the text as the reference solver does: its
  sweeps stop after \<open>k\<close> reads, for every \<open>k\<close> up to the reads of the reference solver on it.\<close>

ML_val \<open>
let
  val ctxt = Config.put Coercion_Inference.coercion_legacy false \<^context>;
  (*the result of src, and the names of the exceptions that left fits*)
  fun counted ctxt' src =
    let
      val counts as {fits_raised, ...} = T11_Kinds.new_counts ();
      val r = T11_Setup.read (T11_Kinds.Counts.put (SOME counts) ctxt') src;
    in (T11_Setup.result ctxt r, ! fits_raised) end;
  fun raised names = "the exceptions that left fits: " ^ commas_quote (rev names);
  (*the guard's clash*)
  val e6 =
    Prototype_Readings.settings |> map_filter (fn (setting, put) =>
      let val (r, names) = counted (T11_Setup.probed (put ctxt)) \<open>fxl x\<close> in
        if String.isSubstring "nest too deeply" r andalso member (op =) names "CLASH" then NONE
        else SOME ("T12: fxl x under " ^ setting ^ ", " ^ raised names ^ ": " ^ r)
      end);
  val src = \<open>?vfa n\<close>;
  val reference = Config.put Coercion_Inference.solver "reference" ctxt;
  val expected = #1 (counted reference src);
  val reads =
    let
      val cs =
        Coercion_Inference.infer_operation_counts reference (T11_Setup.batch reference src);
      fun get key = the_default 0 (AList.lookup (op =) cs key);
    in
      get "constraints and parameters read by a sweep of G" +
        get "constraints read by passes of the forced steps"
    end;
  val runs = map (fn k => (k, counted (Prototype_Readings.auto_sweeps k ctxt) src)) (0 upto reads);
  val differ =
    runs |> map_filter (fn (k, (r, _)) =>
      if r = expected then NONE
      else SOME ("T14 (d): ?vfa n after " ^ string_of_int k ^ " reads: " ^ r));
  val inside =
    filter (fn (_, (_, names)) => member (op =) names "OVER_BUDGET") runs |> length;
in
  Prototype_Readings.conclude
    (e6 @ differ @
      (if inside > 0 then []
       else ["T14 (d): no hand-over of ?vfa n, after 0 to " ^ string_of_int reads ^
         " reads, lands inside a trial of fits"]))
end
\<close>

text \<open>The solves: one, and a copy solved for each final round.  \<open>tsel0\<close> has a type without
  parameters: the inner node is decided at the first fixpoint and marks it, so it is decided at the
  next one, without a final round.  \<open>?vpick\<close> is decided once the forced steps give its argument a
  type.  The object of \<open>H.parent\<close> is in the part of its result, which waits: a final round.
  In \<open>at_mon H w \<and> prd (dot_f H) \<and> sqrt k0 = 0\<close> the object of \<open>H.f\<close> has the type
  \<open>?a grp\<close>, and \<open>?a\<close> is in one constraint, \<open>?w <: ?a mon\<close>.  C0 gives \<open>w\<close> the head
  \<open>mon\<close> of its first use, and the forced steps remove the constraint without assigning
  \<open>?a\<close>: the node is examined at the next fixpoint, and decided there.  In the \<open>tsel1\<close> text the same happens to
  \<open>H.f\<close> after \<open>tsel1\<close> was decided and \<open>tsel0\<close> examined again: the decision of \<open>H.f\<close> marks
  \<open>tsel0\<close> past the decided \<open>tsel1\<close> (11.4).  The attempt reads \<open>(\<lambda>t. dot_px t) p = n\<close>: the
  node waits on the type of \<open>t\<close> and is examined again when it is bound (11.3), without a final
  round.  The payload of \<open>pdot\<close> is an equation: no final round.  \<open>wpick\<close> is examined again
  when the type it read with \<open>inst\<close> changes, at -100 and at stage 0: no final round.  In the
  attempt the other node of \<open>?vsq\<close> takes the head's decision without an examination of its own; in
  the solver both nodes are examined at one fixpoint, and the second answer is not applied.  The
  node \<open>?vsq\<close> in the decided term of \<open>fsq\<close> takes the head's decision at once, without an
  examination of its own, except in the attempt of \<open>on_real (fsq n) \<and> ?vsq n = k0\<close>, where its
  own decision is the head's.  The decision of the node \<open>dot_px\<close> in the decided term of \<open>fpx\<close>
  marks \<open>tsel0\<close> past \<open>fpx\<close>; in \<open>fts3 (fpx p)\<close> it marks the node \<open>tsel0\<close> found in
  the decided term of \<open>fts3\<close>, which took \<open>fpx p\<close> as its argument: no final round.  In
  \<open>fts4 (fid (fpxs q)) r\<close>, \<open>fid\<close> and \<open>fpxs\<close> are decided at the first fixpoint and \<open>fts4\<close> at
  the second, where the node \<open>tsel0\<close> of its decided term takes \<open>fid\<close> as its child; \<open>dot_px\<close>,
  found in the decided term of \<open>fpxs\<close>, is decided at the third, after \<open>tsel0\<close> was examined,
  and marks it past \<open>fpxs\<close> and \<open>fid\<close>, at which the path compression of the first fixpoint
  left \<open>fpxs\<close> pointing (11.4): no final round.  \<open>bsel (cbs n)\<close> is read by the attempt.  In
  \<open>fkn x \<and> on_real wpickf\<close> the attempt has one final round, which decides \<open>wpickf\<close> at \<open>?'k = nat\<close>.
  The solver does not examine \<open>fkn\<close>, the type of its argument being in a subtype constraint: its
  first final round decides \<open>fkn\<close> only, its copy reading \<open>?'k\<close> as a parameter, so that the attempt's
  answer is not taken from the memo; the second decides \<open>wpickf\<close>: three final rounds.
  In \<open>?vfa n\<close> the solver examines the node once: it asks \<open>fits\<close> of both candidates, two fit
  trials, and decides \<open>pint\<close>.  The kinds report nothing here, so that \<open>vrelb 0 i\<close>, the example of
  11.4, ends in the inference's own error: its counts include the failed attempt's one examination
  and one final round; the solver examines the node once at -100, where both candidates fit (two
  fit trials), does not examine it again when the choice step sets \<open>0 :: int\<close>, and leaves it
  undecided after one final round.  A second examination would add one; none at -100 would remove
  one.\<close>

ML_val \<open>
T11_Setup.counts (Config.put T11_Kinds.silent_report true \<^context>) "readings_t11_counts.txt"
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
  \<open>on_real (pdot pl p)\<close>,
  \<open>on_real wpick \<and> wtag s = n\<close>,
  \<open>wpick = x \<and> wtag s = n\<close>,
  \<open>?vsq n = k0 \<and> sqrt (?vsq n) = r\<close>,
  \<open>?vsq n = k0 \<and> fsq n = k0\<close>,
  \<open>on_real (fsq n) \<and> ?vsq n = k0\<close>,
  \<open>?vsq n = k0 \<and> on_real (fsq n)\<close>,
  \<open>tsel0 (str2 (fpx p)) r = r \<and> sqrt k0 = 0\<close>,
  \<open>fts3 (fpx p) r = r \<and> sqrt k0 = 0\<close>,
  \<open>fts4 (fid (fpxs q)) r = r \<and> sqrt k0 = 0\<close>,
  \<open>cwa k0 \<and> cwn (THE z. on_real z)\<close>,
  \<open>bsel (cbs n)\<close>,
  \<open>fkn x \<and> on_real wpickf\<close>,
  \<open>ftt (dot_px pz) \<and> pz = p\<close>,
  \<open>ftt (dot_px pz) \<and> pz = p \<and> sqrt k0 = 0\<close>,
  \<open>?vfa n\<close>,
  \<open>vrelb 0 i\<close>]
\<close>

text \<open>A \<open>Refine\<close> that the type of the node already satisfies leaves the type as it is
  (11.4): with \<open>t11_refine_again\<close> the var kind answers \<open>Refine\<close> again on \<open>?c grp\<close>, and the
  node is not examined again.  Read under a time limit: an engine that renames the type examines
  the node without end.\<close>

ML_val \<open>
T11_Setup.with_probe (fn ctxt0 =>
Prototype_Readings.check_lines ctxt0 "readings_t11_refine.txt" (fn setting =>
let
  val ctxt =
    setting |> Config.put Coercion_Inference.coercion_legacy false
    |> Config.put T11_Kinds.refine_again true;
  fun rd ctxt' src =
    Exn.result (Timeout.apply (Time.fromSeconds 10) (Syntax.read_term ctxt'))
      (Syntax.implode_input src);
  fun lines src =
    [Input.string_of src,
     "  on:  " ^ T11_Setup.result ctxt (rd ctxt src),
     "  off: " ^ T11_Setup.result ctxt (rd (Config.put Subtyping.coercion_enabled false ctxt) src)];
in maps lines [\<open>?vone = Gn\<close>, \<open>?vone = Gn \<and> sqrt k0 = 0\<close>] end)) \<^context>
\<close>

text \<open>Learning runs (D14): the attempt of 7.1 makes one, which the memo serves to the solver's
  first final round; two unrelated nodes of the kind share one.  With a node of the var kind in
  the same final round, its head reaches the learning run as a free variable: no "Unbound schematic
  variable", and the var kind is not asked there.\<close>

ML_val \<open>
T11_Setup.with_probe (fn ctxt =>
T11_Setup.learning ctxt "readings_t11_learning.txt"
 [\<open>(\<lambda>t. ldot_xpos t) (mk k) + r\<close>,
  \<open>(\<lambda>t. ldot_xpos t) (mk k) < sqrt 2\<close>,
  \<open>on_real ((\<lambda>t. ldot_xpos t) (mk k) + r) \<and> on_real ((\<lambda>t. ldot_xpos t) (mk j) + r2)\<close>,
  \<open>vmul ((\<lambda>t. ldot_val t) (mk k)) y1\<close>,
  \<open>vmul ((\<lambda>t. ldot_val t) (mk k)) y1 = r \<and> sqrt n = 0\<close>,
  \<open>(\<lambda>t. ldot_xpos t) (mk k) = i\<close>]) \<^context>
\<close>

text \<open>The last check (11.6) asks each kind about its nodes decided in final rounds, and in its
  \<open>batch ()\<close> they stay nodes (11.2), so that a kind that makes its learning run there too finds
  its heads.  Here the learn kind makes its learning run on all its nodes before it decides, as
  the \<open>examine_final\<close> of dot_syntax (11.8); the last check's run is the second.  A node decided
  by its type at a fixpoint is not asked (\<open>ldot_xpos (mkP i) + r\<close>: no learning run).\<close>

ML_val \<open>
T11_Setup.with_probe (fn ctxt =>
T11_Setup.learning ctxt "readings_t11_last_check.txt"
 [\<open>(\<lambda>t. ldot_xpos t) (mk k) + r\<close>,
  \<open>on_real ((\<lambda>t. ldot_xpos t) (mk k) + r) \<and> on_real ((\<lambda>t. ldot_xpos t) (mk j) + r2)\<close>,
  \<open>ldot_xpos (mkP i) + r\<close>]) (Config.put T11_Kinds.learn_always true \<^context>)
\<close>

text \<open>A kind that is not active looks at no head (11.2): every kind off, a text with the
  heads of four of them.  With the kinds on, a batch without a node is looked at only by the search
  for a node: the generation looks up no head.\<close>

ML_val \<open>
T11_Setup.with_probe (fn ctxt0 =>
Prototype_Readings.check_lines ctxt0 "readings_t11_inactive.txt" (fn setting =>
let
  val on = Config.put Coercion_Inference.coercion_legacy false setting;
  val off =
    on |> fold (fn c => Config.put c false)
      [T11_Kinds.field_active, T11_Kinds.learn_active, T11_Kinds.var_active,
       T11_Kinds.term_active, T11_Kinds.fixed_active, T11_Kinds.tagged_active];
  fun lines ctxt kinds src =
    let
      val counts as {recognized, ...} = T11_Kinds.new_counts ();
      val t = T11_Setup.read (T11_Kinds.Counts.put (SOME counts) ctxt) src;
    in
      [Input.string_of src ^ ", the kinds " ^ kinds, "  " ^ T11_Setup.result \<^context> t,
       "  " ^ string_of_int (! recognized) ^ " calls of recognize"]
    end;
in
  lines off "off" \<open>on_real (ldot_xpos (dot_px p)) \<and> tsel ?vpick r = r\<close> @
    lines on "on" \<open>on_real (pn n)\<close>
end)) \<^context>
\<close>

end


section \<open>T17: the calls of \<open>decided\<close> (11.6)\<close>

text \<open>The reports of \<open>decided\<close> go out exactly when the typing report does: once for each check
  that succeeds as a whole with reports on.  Every T11 kind notes its calls under
  \<open>t11_record_decided\<close> (\<open>T11_Kinds.recording\<close>).  \<open>ovl\<close> has no instance at \<open>bool\<close>, so adhoc
  overloading rejects it after stage 0; \<open>AMBX\<close> parses as \<open>amb_ok\<close> and as \<open>ovl\<close>; the check
  \<open>t17_nested\<close> at stage 50 runs a check of its own on an unrelated term.  Whether the checks that
  disambiguate the parse trees report depends on the tree (they do not where concept is merged in):
  for the ambiguous parse the calls are compared with the checks of \<open>amb_ok\<close> that reach the last
  stage with reports on, which \<open>t17_last\<close> counts.\<close>

consts amb_ok :: bool ovl :: 'a ovl_n :: nat ovl_i :: int

adhoc_overloading ovl \<rightleftharpoons> ovl_n ovl_i

notation (input) amb_ok (\<open>AMBX\<close>) and ovl (\<open>AMBX\<close>)

ML \<open>
structure T17 =
struct

val nested = Attrib.setup_config_bool \<^binding>\<open>t17_nested\<close> (K false);

val _ =
  Theory.setup (Context.theory_map
    (Syntax_Phases.term_check' 50 "t17_nested" (fn _ => fn ctxt =>
      (if Config.get ctxt nested then
        ignore (Syntax.check_terms (Config.put nested false ctxt) [Free ("t17_unrelated", dummyT)])
       else ();
       NONE))));

(*the checks with reports on that reach the last stage on terms with amb_ok*)
val last = Synchronized.var "t17_last" 0;

val _ =
  Theory.setup (Context.theory_map
    (Syntax_Phases.term_check' 10000 "t17_last" (fn ts => fn ctxt =>
      (if Context_Position.reports_enabled ctxt andalso
          exists (Term.exists_Const (fn (c, _) => c = \<^const_name>\<open>amb_ok\<close>)) ts
       then Synchronized.change last (Integer.add 1) else ();
       NONE))));

fun string_of_term ctxt = Pretty.unformatted_string_of o Syntax.pretty_term ctxt;

fun string_of_call ctxt (name, items) =
  name ^ ": " ^
    commas (items |> map (fn (h, t) =>
      string_of_term ctxt h ^ " \<mapsto> " ^ string_of_term ctxt t));

(*as T11_Setup.result, an error's markup removed before its first line is taken: a line of a
  marked-up message is not well-formed on its own*)
fun result ctxt (Exn.Exn (ERROR msg)) =
      "ERROR " ^ hd (split_lines (Protocol_Message.clean_output msg))
  | result ctxt res = T11_Setup.result ctxt res;

(*a case: its label, what read gives with the calls noted, and the calls, as a multiset*)
fun case_lines label ctxt read =
  let
    val _ = T11_Kinds.take_decided_log ();
    val result = read (Config.put T11_Kinds.record_decided true ctxt);
    val calls = sort_strings (map (string_of_call ctxt) (T11_Kinds.take_decided_log ()));
  in
    [label, "  " ^ result, "  calls: " ^ string_of_int (length calls)] @
      map (prefix "    ") calls
  end;

fun text_case label ctxt src =
  case_lines (label ^ ": " ^ Input.string_of src) ctxt
    (fn ctxt' => result ctxt (T11_Setup.read ctxt' src));

(*a case whose checks are counted by t17_last: the calls of one check, which every such check makes
  the same*)
fun counted_case label ctxt src =
  let
    val _ = Synchronized.change last (K 0);
    val label' = label ^ ": " ^ Input.string_of src;
    val (head, calls) =
      chop 2 (case_lines label' ctxt (fn ctxt' => result ctxt (T11_Setup.read ctxt' src)));
    val k = Synchronized.value last;
    val n = length calls - 1;
    val distinct_calls = distinct (op =) (tl calls);
    val _ =
      if k > 0 andalso n = k * length distinct_calls andalso
        forall (fn c => length (filter (fn c' => c' = c) (tl calls)) = k) distinct_calls
      then ()
      else
        error (label' ^ ": " ^ string_of_int n ^ " calls in " ^ string_of_int k ^
          " checks with reports on");
  in head @ ["  calls: those of one check, in each check with reports on"] @ distinct_calls end;

end
\<close>

context
  fixes p :: pt and q :: pt2 and n k0 :: nat and b :: bool
begin

ML_val \<open>
T11_Setup.with_probe (fn ctxt0 =>
Prototype_Readings.check_lines ctxt0 "readings_t17.txt" (fn setting =>
let
  val on = Config.put Coercion_Inference.coercion_legacy false setting;
  val off = Config.put Subtyping.coercion_enabled false on;
  val census = Config.put Coercion_Inference.census;
  fun direct label infer ctxt src =
    T17.case_lines (label ^ ": " ^ Input.string_of src) ctxt (fn ctxt' =>
      Exn.result (infer ctxt') (T11_Setup.batch ctxt' src)
      |> (fn Exn.Res ts => Prototype_Readings.show_terms ctxt ts
           | Exn.Exn exn => "EXCEPTION " ^ Runtime.exn_message exn));
in
  ["reports enabled: " ^ Value.print_bool (Context_Position.reports_enabled on)] @
  T17.text_case "two kinds, nested nodes, a node found in a decided term, two nodes of ?vsq" on
    \<open>?vsq n = k0 \<and> fsq n = k0 \<and> on_real (dot_px (dot_pq q))\<close> @
  T17.text_case "the attempt gives the reading" on \<open>dot_px p = n\<close> @
  T17.text_case "the solver gives the reading" on \<open>on_real (dot_px p)\<close> @
  T17.text_case "coercions off" off \<open>dot_px p = n\<close> @
  Isabelle_System.with_tmp_dir "t17" (fn dir =>
    T17.text_case "census, the engine's reading" (census (File.standard_path dir) on)
      \<open>on_real (dot_px p)\<close> @
    T17.text_case "census, stock's reading"
      (census (File.standard_path dir) (Config.put Coercion_Inference.coercion_legacy true on))
      \<open>on_real (dot_px p)\<close>) @
  T17.text_case "a later stage fails, ovl at bool" on \<open>dot_px p = n \<and> ovl\<close> @
  T17.text_case "a later stage fails, ovl at bool, coercions off" off \<open>dot_px p = n \<and> ovl\<close> @
  T17.text_case "stage 100 fails, a dummy pattern" on \<open>dot_px p = _\<close> @
  T17.text_case "stage 100 fails, a dummy pattern, coercions off" off \<open>dot_px p = _\<close> @
  T17.text_case "the inference fails, a node undecided" on \<open>dot_ih b\<close> @
  T17.text_case "the inference fails, a clash" on \<open>dot_px p = b\<close> @
  T17.text_case "invisible" (Context_Position.set_visible false on) \<open>dot_px p = n\<close> @
  direct "Deferred_Node.infer_types" Deferred_Node.infer_types off \<open>dot_px p = n\<close> @
  direct "Coercion_Inference.infer" Coercion_Inference.infer on \<open>on_real (dot_px p)\<close> @
  T17.text_case "a nested check" (Config.put T17.nested true on) \<open>dot_px p = n\<close> @
  T17.counted_case "an ambiguous parse" on \<open>dot_px p = n \<and> AMBX\<close> @
  T17.counted_case "an ambiguous parse, coercions off" off \<open>dot_px p = n \<and> AMBX\<close>
end)) \<^context>
\<close>

end

end
