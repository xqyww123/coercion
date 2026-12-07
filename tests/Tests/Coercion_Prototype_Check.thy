theory Coercion_Prototype_Check
  imports Coercion_Prototype_Test
begin

text \<open>Lists are read like any nested term: the engine has no rule for \<open>Cons\<close> and \<open>Nil\<close>, so
  the readings of the orders and of the ways of writing a list (brackets, \<open>#\<close>, \<open>Cons\<close> by name)
  are recorded, not asserted to agree.  And an abstraction with a typed binder that the map
  function of \<open>fun\<close> coerces is rebound at the type of its context.\<close>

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
