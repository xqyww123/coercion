theory Coercion_Redesign_Ereal
  imports Coercion_Redesign "HOL-Library.Extended_Real"
begin

text \<open>Texts that decide the rules by which first use types an untyped variable (the pass, C0 by
  its test, no check after its steps), from the probes of the redesign: each list is read with
  the switch \<open>Coercion_Inference.first_use\<close> on, under every setting of the solver, and compared
  with its record \<open>readings_redesign_ereal_k.first_use.txt\<close>.  Where the order of operands is the
  point, both orders are texts of their own.\<close>

context
  fixes f :: "complex \<Rightarrow> bool" and g :: "ereal \<Rightarrow> bool"
begin

ML_val \<open>
Prototype_Readings.compare_all (Prototype_Readings.first_use_only \<^context>)
  "readings_redesign_ereal_1.txt"
 [\<open>f x \<and> g y \<and> x = y\<close>,
  \<open>f x \<and> g y \<and> id x = y\<close>,
  \<open>f (x::real) \<and> g y \<and> x = y\<close>,
  \<open>(h \<longlongrightarrow> \<infinity>) at_top \<and> (h (x::real) :: real) > 0\<close>]
\<close>

end

text \<open>Heads that are not comparable (the re-review's rulings 4 and 13).\<close>

context
  fixes e :: enat and r :: real and cc :: complex and er :: ereal and n0 :: nat
begin

ML_val \<open>
Prototype_Readings.compare_all (Prototype_Readings.first_use_only \<^context>)
  "readings_redesign_ereal_2.txt"
 [\<open>S = {x, e, r}\<close>,
  \<open>S = {x, r, e}\<close>,
  \<open>S = {e, x, r}\<close>,
  \<open>S = {x, cc, er}\<close>,
  \<open>S = {x, er, cc}\<close>,
  \<open>xs = [x, e, r]\<close>,
  \<open>xs = [x, r, e]\<close>]
\<close>

end

end
