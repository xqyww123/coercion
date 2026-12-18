theory Coercion_Redesign6
  imports Coercion_Redesign5
begin

text \<open>Texts that decide the rules by which first use types an untyped variable (the pass, C0 by
  its test, no check after its steps), from the probes of the redesign: each list is read with
  the switch \<open>Coercion_Inference.first_use\<close> on, under every setting of the solver, and compared
  with its record \<open>readings_redesign_6_k.first_use.txt\<close>.  Where the order of operands is the
  point, both orders are texts of their own.\<close>

text \<open>Review 4, ruling 2: a head that an earlier operand gave, met by an operand with a typed and
  an untyped part, in both component orders.  Expected: \<open>x :: real\<close> in the first eight texts of
  the first list.  The last three are controls in which no operand of the application of \<open>x\<close>
  raises the head \<open>nat\<close>, so \<open>x :: nat\<close> as written (in the other order of the first one,
  \<open>y\<close> is typed \<open>real\<close> first, and so is \<open>x\<close>).  Expected: \<open>g :: nat \<Rightarrow> bool\<close> in
  every text of the second.\<close>

consts
  c6aa :: "'a \<Rightarrow> 'a \<times> 'a \<Rightarrow> bool"
  c6ab :: "'a \<Rightarrow> 'a \<times> 'b \<Rightarrow> 'a \<Rightarrow> bool"
  c6ba :: "'a \<Rightarrow> 'b \<times> 'a \<Rightarrow> 'a \<Rightarrow> bool"
  c6ar :: "'a \<Rightarrow> 'a \<times> real \<Rightarrow> 'a \<Rightarrow> bool"
  c6ra :: "'a \<Rightarrow> real \<times> 'a \<Rightarrow> 'a \<Rightarrow> bool"
  c6ff :: "('a \<Rightarrow> bool) \<Rightarrow> ('a \<Rightarrow> bool) \<times> ('a \<Rightarrow> bool) \<Rightarrow> bool"
  c6fb :: "('a \<Rightarrow> bool) \<Rightarrow> ('a \<Rightarrow> bool) \<times> 'b \<Rightarrow> ('a \<Rightarrow> bool) \<Rightarrow> bool"
  c6bf :: "('a \<Rightarrow> bool) \<Rightarrow> 'b \<times> ('a \<Rightarrow> bool) \<Rightarrow> ('a \<Rightarrow> bool) \<Rightarrow> bool"
  c6oc :: "complex \<Rightarrow> bool"

context
  fixes n0 :: nat and i0 :: int and r :: real and r2 :: real and bb :: bool
begin

ML_val \<open>
Prototype_Readings.compare_all (Prototype_Readings.first_use_only \<^context>)
  "readings_redesign_6_1.txt"
 [\<open>c6aa n0 (r, x)\<close>,
  \<open>c6aa n0 (x, r)\<close>,
  \<open>c6ab n0 (x, y) r\<close>,
  \<open>c6ba n0 (y, x) r\<close>,
  \<open>c6ar n0 (x, i0) r\<close>,
  \<open>c6ar n0 (x, r2) r\<close>,
  \<open>c6ra n0 (i0, x) r\<close>,
  \<open>c6ra n0 (r2, x) r\<close>,
  \<open>c6aa n0 (x, y) \<and> c6aa y (r, r2)\<close>,
  \<open>c6ar n0 (x, r2) n0\<close>,
  \<open>c6ar n0 (x, i0) n0\<close>]
\<close>

ML_val \<open>
Prototype_Readings.compare_all (Prototype_Readings.first_use_only \<^context>)
  "readings_redesign_6_2.txt"
 [\<open>c6ff on_real (c3fn, g)\<close>,
  \<open>c6ff on_real (g, c3fn)\<close>,
  \<open>c6fb on_real (g, y) c3fn\<close>,
  \<open>c6bf on_real (y, g) c3fn\<close>,
  \<open>c6fb on_real (g, i0) c3fn\<close>,
  \<open>c6fb on_real (g, on_real) c3fn\<close>]
\<close>

text \<open>The same at a head that has nothing above it (\<open>complex\<close>): no forced step may give it to
  the untyped part while it may still be lowered.  Expected: \<open>g :: nat \<Rightarrow> bool\<close>.\<close>

ML_val \<open>
Prototype_Readings.compare_all (Prototype_Readings.first_use_only \<^context>)
  "readings_redesign_6_3.txt"
 [\<open>c6ff c6oc (c3fn, g)\<close>,
  \<open>c6ff c6oc (g, c3fn)\<close>,
  \<open>c6fb c6oc (g, i0) c3fn\<close>,
  \<open>c6bf c6oc (i0, g) c3fn\<close>]
\<close>

text \<open>The element type of a set, raised at an invariant place, is the first-use type of its
  untyped element: a later operator works at that type.  Expected: \<open>x, z :: real\<close>.\<close>

ML_val \<open>
Prototype_Readings.compare_all (Prototype_Readings.first_use_only \<^context>)
  "readings_redesign_6_4.txt"
 [\<open>S = {x, n0, r} \<and> z = x + n0\<close>,
  \<open>S = {r, n0, x} \<and> z = x + n0\<close>]
\<close>

end

text \<open>Review 6, E1: one typing in all orders of the set elements, with a constructor without a map
  function, and with \<open>nth\<close> a coercion into \<open>fun\<close>.\<close>

context
  fixes nb :: "nat box" and ns :: "nat list" and rs :: "real list"
begin

ML_val \<open>
Prototype_Readings.same_types_in_all_orders (Prototype_Readings.first_use_only \<^context>)
  "readings_redesign_6_5.txt"
 [\<open>S = {xs, nb, rs}\<close>]
\<close>

end

context
  fixes gr :: "nat \<Rightarrow> real" and ns :: "nat list" and rs :: "real list"
  notes [[coercion nth]]
begin

ML_val \<open>
Prototype_Readings.same_types_in_all_orders (Prototype_Readings.first_use_only \<^context>)
  "readings_redesign_6_6.txt"
 [\<open>S = {gr, ns, x}\<close>,
  \<open>S = {gr, ns, x, rs}\<close>]
\<close>

end

end
