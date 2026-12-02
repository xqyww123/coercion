theory Coercion_Prototype_R4_Examples
  imports Coercion_Prototype_Main
begin

text \<open>The declarations of \<^file>\<open>~~/src/HOL/ex/Coercion_Examples.thy\<close>, mirrored for the prototype.\<close>

abbreviation nat_of_bool :: "bool \<Rightarrow> nat" where "nat_of_bool \<equiv> of_bool"
declare [[coercion nat_of_bool, xcoercion nat_of_bool]]
declare [[coercion int, xcoercion int]]
declare [[coercion_map map, xcoercion_map map]]
declare [[coercion_map "\<lambda> f g h . g o h o f", xcoercion_map "\<lambda> f g h . g o h o f"]]
primrec map_prod :: "('a \<Rightarrow> 'c) \<Rightarrow> ('b \<Rightarrow> 'd) \<Rightarrow> ('a * 'b) \<Rightarrow> ('c * 'd)" where
  "map_prod f g (x,y) = (f x, g y)"
declare [[coercion_map map_prod, xcoercion_map map_prod]]

consts
  bnn :: "(bool \<Rightarrow> nat) \<Rightarrow> nat"
  nb :: "nat \<Rightarrow> bool"
  ab :: "'a \<Rightarrow> bool"
  cbool :: "'a \<Rightarrow> bool"
  cnat :: "'a \<Rightarrow> nat"
  cint :: "'a \<Rightarrow> int"
  funfun :: "('a \<Rightarrow> 'b) \<Rightarrow> 'a \<Rightarrow> 'b"
  flip :: "('a \<Rightarrow> 'b \<Rightarrow> 'c) \<Rightarrow> 'b \<Rightarrow> 'a \<Rightarrow> 'c"
  ii :: "int \<Rightarrow> int"
  aaa :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"
  nlist :: "nat list"
  ilil :: "int list \<Rightarrow> int list"
  g :: "int \<Rightarrow> int"
  h :: "nat \<Rightarrow> nat"

definition xs :: "bool list" where "xs = [True]"
definition ys :: "bool list list list list list" where "ys=[[[[[True]]]]]"

typedecl ('a, 'b, 'c) F
consts Fmap :: "('a \<Rightarrow> 'd) \<Rightarrow> ('a, 'b, 'c) F \<Rightarrow> ('d, 'b, 'c) F"
consts z :: "(bool, nat, bool) F"
declare [[coercion_map "Fmap :: ('a \<Rightarrow> 'd) \<Rightarrow> ('a, 'b, 'c) F \<Rightarrow> ('d, 'b, 'c) F",
  xcoercion_map "Fmap :: ('a \<Rightarrow> 'd) \<Rightarrow> ('a, 'b, 'c) F \<Rightarrow> ('d, 'b, 'c) F"]]

ML_val \<open>
Prototype_Readings.compare_all \<^context> "readings_r4_examples.txt"
 [\<open>(1::nat) = True\<close>, \<open>True = (1::nat)\<close>, \<open>(1::nat) = (True = (1::nat))\<close>, \<open>(=) (True = (1::nat))\<close>,
  \<open>[1::nat,True]\<close>, \<open>[True,1::nat]\<close>, \<open>[1::nat] = [True]\<close>, \<open>[True] = [1::nat]\<close>,
  \<open>[[True]] = [[1::nat]]\<close>, \<open>[[[[[[[[[[True]]]]]]]]]] = [[[[[[[[[[1::nat]]]]]]]]]]\<close>,
  \<open>[[True],[42::nat]] = rev [[True]]\<close>, \<open>rev [10000::nat] = [False, 420000::nat, True]\<close>,
  \<open>\<lambda> x . x = (3::nat)\<close>, \<open>(\<lambda> x . x = (3::nat)) True\<close>, \<open>map (\<lambda> x . x = (3::nat))\<close>,
  \<open>map (\<lambda> x . x = (3::nat)) [True,1::nat]\<close>, \<open>bnn nb\<close>, \<open>bnn ab\<close>,
  \<open>\<lambda> x . x = (3::int)\<close>, \<open>map (\<lambda> x . x = (3::int)) [True]\<close>,
  \<open>map (\<lambda> x . x = (3::int)) [True,1::nat]\<close>,
  \<open>map (\<lambda> x . x = (3::int)) [True,1::nat,1::int]\<close>,
  \<open>[1::nat,True,1::int,False]\<close>,
  \<open>map (map (\<lambda> x . x = (3::int))) [[True],[1::nat],[True,1::int]]\<close>,
  \<open>[id, cbool, cnat, cint]\<close>, \<open>flip funfun\<close>, \<open>map funfun [id,cnat,cint,cbool]\<close>,
  \<open>map (flip funfun True)\<close>, \<open>map (flip funfun True) [id,cnat,cint,cbool]\<close>,
  \<open>ii (aaa (1::nat) True)\<close>, \<open>map ii nlist\<close>, \<open>ilil nlist\<close>,
  \<open>(xs::nat list)\<close>, \<open>int (1::nat)\<close>, \<open>((True::nat)::int)\<close>, \<open>1::nat\<close>, \<open>nat 1\<close>,
  \<open>(g (1::nat)) + (h 2)\<close>, \<open>g 1\<close>, \<open>1+(1::nat)\<close>, \<open>((1::int) + (1::nat),(1::int))\<close>,
  \<open>ys=[[[[[1::nat]]]]]\<close>, \<open>z :: (nat, nat, bool) F\<close>]
\<close>

ML_val \<open>
Prototype_Readings.compare_pattern_all \<^context> "readings_r4_examples_pattern.txt"
 [\<open>(\<lambda> x . x = (3::nat)) True\<close>, \<open>bnn nb\<close>, \<open>bnn ab\<close>]
\<close>

consts
  case_nil :: "'a \<Rightarrow> 'b"
  case_cons :: "('a \<Rightarrow> 'b) \<Rightarrow> ('a \<Rightarrow> 'b) \<Rightarrow> 'a \<Rightarrow> 'b"
  case_abs :: "('c \<Rightarrow> 'b) \<Rightarrow> 'b"
  case_elem :: "'a \<Rightarrow> 'b \<Rightarrow> 'a \<Rightarrow> 'b"
declare [[coercion_args case_cons - -, xcoercion_args case_cons - -]]
declare [[coercion_args case_abs -, xcoercion_args case_abs -]]
declare [[coercion_args case_elem - +, xcoercion_args case_elem - +]]

ML_val \<open>
Prototype_Readings.compare_all \<^context> "readings_r4_examples_case.txt"
 [\<open>case_cons (case_abs (\<lambda>n. case_abs (\<lambda>is. case_elem (((n::nat),(is::int list))) (n#is)))) case_nil\<close>]
\<close>

consts n :: nat m :: nat
ML_val \<open>Prototype_Readings.compare_all \<^context> "readings_r4_examples_minus.txt" [\<open>- (n + m)\<close>]\<close>
declare [[coercion_args uminus -, xcoercion_args uminus -]]
declare [[coercion_args plus + +, xcoercion_args plus + +]]
ML_val \<open>Prototype_Readings.compare_all \<^context> "readings_r4_examples_args.txt" [\<open>- (n + m)\<close>]\<close>

end
