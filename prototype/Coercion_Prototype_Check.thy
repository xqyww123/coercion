theory Coercion_Prototype_Check
  imports Coercion_Prototype_Test
begin

text \<open>List literals: the elements share one type, whatever their order and however the literal
  is written (brackets, \<open>#\<close>, or \<open>Cons\<close> by name); a tail that is no literal is coerced as a
  whole.  And an abstraction with a typed binder that the map function of \<open>fun\<close> coerces is
  rebound at the type of its context.\<close>

context
  fixes r :: real and i :: int and Gs :: "'a grp list" and n :: nat and ns :: "nat list"
begin

ML_val \<open>
Prototype_Readings.compare_all \<^context> "readings_check.txt"
 [\<open>[r, i, y]\<close>,
  \<open>[y, r, i]\<close>,
  \<open>[i, r]\<close>,
  \<open>[r, i]\<close>,
  \<open>map (\<lambda>H :: 'a mon. units H = {}) Gs\<close>,
  \<open>r # i # y # []\<close>,
  \<open>y # r # i # []\<close>,
  \<open>Cons r (Cons i (Cons y Nil))\<close>,
  \<open>Cons y (Cons r (Cons i Nil))\<close>,
  \<open>r # [i, y]\<close>,
  \<open>r # n # ns\<close>,
  \<open>n # r # ns\<close>,
  \<open>r # ([i, y] :: int list)\<close>,
  \<open>[r, i] @ [y]\<close>]
\<close>

end

end
