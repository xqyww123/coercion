theory Coercion_Loss_Main
  imports Coercion_Prototype_Main
begin

text \<open>Texts of T15 on \<open>Main\<close>, which declares no map function: the binder rule takes an
  abstraction to a type that an instantiation states, with the coercion at its body (7.3); F8
  (7.5); the value type of a binder with a written type is no coercion target, so the outer
  constraint takes the whole abstraction (7.3), which needs the map function of fun.\<close>

typedecl 'a mon
typedecl 'a grp
typedecl small
typedecl big
typedecl 'a box
typedecl tg

consts
  g2m :: "'a grp \<Rightarrow> 'a mon"
  s2b :: "small \<Rightarrow> big"
  unbox :: "'a box \<Rightarrow> 'a"
  tg2box :: "tg \<Rightarrow> big box"
  box2list :: "'a box \<Rightarrow> 'a list"

declare [[coercion g2m]] [[coercion s2b]] [[coercion tg2box]] [[coercion box2list]]

context
  fixes y :: big and b :: "small box"
begin

ML_val \<open>
let
  val texts =
   [\<open>y = unbox (id b)\<close>,
    \<open>(\<lambda>H::'a grp. H) :: 'a grp \<Rightarrow> 'a mon\<close>];
in
Prototype_Readings.recorded \<^context> "readings_loss_main.txt" (fn ctxt =>
 (Prototype_Readings.reading_case ctxt (Prototype_Readings.show ctxt)
   ("ext[of \"\<lambda>H. H\" \"\<lambda>H. g2m H\"]", fn ctxt =>
      Thm.prop_of
        (Rule_Insts.of_rule ctxt
          ([SOME (Syntax.implode_input \<open>\<lambda>H. H\<close>),
            SOME (Syntax.implode_input \<open>\<lambda>H. g2m H\<close>)], []) [] @{thm ext})) ::
  Prototype_Readings.readings I Prototype_Readings.show ctxt texts,
  Prototype_Readings.property_failures ctxt texts))
end
\<close>

end

end
