theory Coercion_Prototype_Order
  imports Coercion_Prototype_R5_Merge_Cycle
begin

text \<open>Constraints between two parameters that enter against the maintained topological order
  (F6 of the plan, in the incremental solver): each way the search for a cycle ends.  Under the
  check against a sweep (T14 (b)) the order is compared with the constraints at every fixpoint.

  \<open>vbox\<close> has a covariant argument and coercions into it and out of it, so that no forced step
  gives a parameter this head.\<close>

typedecl 'a vsub
typedecl 'a vbox
typedecl 'a vsup
consts
  sub2box :: "'a vsub \<Rightarrow> 'a vbox"
  box2sup :: "'a vbox \<Rightarrow> 'a vsup"
  map_vbox :: "('a \<Rightarrow> 'b) \<Rightarrow> 'a vbox \<Rightarrow> 'b vbox"
  mk_vbox :: "'a \<Rightarrow> 'a vbox"
  un_vbox :: "'a vbox \<Rightarrow> 'a"
  feed :: "'a \<Rightarrow> ('a \<Rightarrow> bool) \<Rightarrow> bool"
  anyp :: "'a \<Rightarrow> bool"
  fxa :: "('z \<Rightarrow> 'z) \<Rightarrow> 'z \<Rightarrow> 'z"

declare [[coercion sub2box, xcoercion sub2box]]
declare [[coercion box2sup, xcoercion box2sup]]
declare [[coercion_map map_vbox, xcoercion_map map_vbox]]

context
  fixes n0 :: nat and c :: bool
begin

text \<open>No cycle.  In the first text the parameters visited forward move right above the lower
  end of the new constraint; in the second and the third also parameters visited backward
  move.\<close>

ML_val \<open>
Prototype_Readings.compare_all \<^context> "readings_order.txt"
 [\<open>on_r (un_vbox (id (mk_vbox (un_vbox (id (mk_vbox (un_vbox (id (mk_vbox n0)))))))))\<close>,
  \<open>feed (un_vbox (id (mk_vbox n0)))
    (\<lambda>z. feed (un_vbox (id (mk_vbox z))) (\<lambda>z. feed (un_vbox (id (mk_vbox z))) (\<lambda>z. on_r z)))\<close>,
  \<open>on_r (un_vbox (id (mk_vbox
    (if c then un_vbox (id (mk_vbox (un_vbox (id (mk_vbox n0)))))
     else un_vbox (id (mk_vbox (un_vbox (id (mk_vbox n0)))))))))\<close>]
\<close>

text \<open>A cycle.  In the first text only the forward step of the search finds it, in the second
  only the backward step, in the third only the test for a parameter that one step reaches from
  both sides.\<close>

ML_val \<open>
Prototype_Readings.compare_all \<^context> "readings_order_cycle.txt"
 [\<open>on_r (fxa (\<lambda>u. u) (id n0)) \<and> on_r n0\<close>,
  \<open>on_r (fx (\<lambda>u. fx (\<lambda>w. g2 (anyp w) (if c then w else u)))) \<and> on_r n0\<close>,
  \<open>on_r (fx (\<lambda>u. id u)) \<and> on_r n0\<close>,
  \<open>on_r (fx (\<lambda>u. id (id u))) \<and> on_r n0\<close>,
  \<open>on_r (fx (\<lambda>u. id (id (id u)))) \<and> on_r n0\<close>]
\<close>

end

end
