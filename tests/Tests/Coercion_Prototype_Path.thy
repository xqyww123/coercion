theory Coercion_Prototype_Path
  imports Coercion_Prototype_Test
begin

text \<open>Two heads without a declared coercion that a path of declared coercions joins (section 6
  of the plan): F3 takes one declared coercion at a time, each with an instance of its own.  Stock
  composes the coercions of the path when the last of them is declared, and takes type variables
  of the same name in two of them for one (4.3 item 19): its composite of \<open>v1\<close> and \<open>v2\<close> has
  the source \<open>(_, nat) t2\<close>.  The patch composes in the same way wherever that succeeds, so that
  the readings of the original inference stay.\<close>

typedecl ('a, 'b) t0
typedecl ('a, 'b) t1
typedecl ('a, 'b) t2
consts
  v1 :: "('a, 'b) t1 \<Rightarrow> (nat, 'b) t0"
  v2 :: "('a, 'b) t2 \<Rightarrow> ('a, nat) t1"
  on0 :: "('a, 'b) t0 \<Rightarrow> bool"

declare [[coercion v1]]
declare [[coercion v2]]

text \<open>Composed in that way, the declaration of \<open>w2\<close> after that of \<open>w1\<close> fails: the composite
  identifies the \<open>'b\<close> of the two.  Only there the patch renames the type variables of the
  coercions apart before it composes them.\<close>

typedecl ('a, 'b) u0
typedecl ('a, 'b) u1
typedecl ('a, 'b) u2
consts
  w1 :: "('a, 'b) u1 \<Rightarrow> ('a, 'b list) u0"
  w2 :: "('a, 'b) u2 \<Rightarrow> ('a, 'b list) u1"
  on_u0 :: "('a, 'b) u0 \<Rightarrow> bool"

declare [[coercion w1]]
declare [[coercion w2]]

text \<open>A pair of heads with a declared coercion that a path joins as well: \<open>d\<close> is declared after
  the path.  F3 takes the declared coercion of a pair wherever it meets the pair, also on the way
  from \<open>k3\<close>.\<close>

typedecl k0
typedecl k1
typedecl k2
typedecl k3
consts
  c1 :: "k1 \<Rightarrow> k0"
  c2 :: "k2 \<Rightarrow> k1"
  c3 :: "k3 \<Rightarrow> k2"
  d :: "k2 \<Rightarrow> k0"
  on_k0 :: "k0 \<Rightarrow> bool"

declare [[coercion c1]]
declare [[coercion c2]]
declare [[coercion c3]]
declare [[coercion d]]

context
  fixes x :: "(nat, int) t2" and y :: "(nat, nat) t2" and u :: "(nat, int) u2"
    and z1 :: k1 and z2 :: k2 and z3 :: k3
begin

ML_val \<open>
Prototype_Readings.compare_all \<^context> "readings_path.txt"
 [\<open>on0 (v1 (v2 x))\<close>,
  \<open>on0 y\<close>,
  \<open>on0 x\<close>,
  \<open>on0 (id x)\<close>,
  \<open>on0 x' \<and> x' = x\<close>,
  \<open>on_u0 u\<close>,
  \<open>on_k0 z1\<close>,
  \<open>on_k0 z2\<close>,
  \<open>on_k0 z3\<close>,
  \<open>on_k0 (if b then z3 else z1)\<close>]
\<close>

end

end
