theory Coercion_Errors
  imports Coercion_Prototype_Test "HOL-Library.Extended_Real"
begin

text \<open>The whole texts of the engine's errors (section 12 of the plan, 13.5 T9): the reason in the
  first line, then the application where it is found as Isabelle shows an application with a type
  error, or the applications whose types do not fit together; the guard at the first application at
  which the types, taken as equal, fail the occurs check; a sentence on the variables in them whose
  types were inferred.  The texts of the owner's review of the drafts (2026-12-20), on
  \<open>Complex_Main\<close> and \<open>Extended_Real\<close> and on stand-in types.\<close>

typedecl 'a monoid
typedecl 'a group
typedecl 'a ring
typedecl 'a lattice
typedecl ('a, 'b) pair2

consts
  group_monoid :: "'a group \<Rightarrow> 'a monoid"
  ring_group :: "'a ring \<Rightarrow> 'a group"
  ring_lattice :: "'a ring \<Rightarrow> 'a lattice"
  munits :: "'a monoid \<Rightarrow> 'a set"
  abelian :: "'a group \<Rightarrow> bool"
  bounded :: "'a lattice \<Rightarrow> bool"
  P_complex :: "complex \<Rightarrow> bool"
  P_ereal :: "ereal \<Rightarrow> bool"
  P_int :: "int \<Rightarrow> bool"
  P_enat :: "enat \<Rightarrow> bool"
  ptwo :: "('a, 'a) pair2 \<Rightarrow> bool"

declare [[coercion group_monoid]] [[coercion ring_group]] [[coercion ring_lattice]]

context
  fixes m n :: nat and i j :: int and r s :: real and q :: rat and c :: complex and e :: ereal
    and w :: enat and b :: bool and xs ys :: "'b list" and A :: "nat set" and B :: "real set"
    and ns :: "nat list" and js :: "int list" and f :: "nat \<Rightarrow> nat"
    and G :: "'a group" and M :: "'a monoid" and R :: "'a ring" and L :: "'a lattice"
    and pq :: "(int, nat) pair2"
begin

ML_val \<open>
Prototype_Readings.compare_errors \<^context> "readings_errors_1.txt"
 [\<open>(k::int) < length xs \<Longrightarrow> xs ! k = y\<close>,
  \<open>xs ! i\<close>,
  \<open>n = b\<close>,
  \<open>sqrt b\<close>,
  \<open>(r :: nat) = n\<close>,
  \<open>(q :: real) < 1\<close>,
  \<open>\<forall>x::real. xs ! x = y\<close>,
  \<open>n m\<close>,
  \<open>length xs n\<close>,
  \<open>map f js\<close>,
  \<open>ns = js @ [r]\<close>,
  \<open>A \<subseteq> B\<close>,
  \<open>A = B\<close>,
  \<open>S = (if b then A else B)\<close>,
  \<open>S = (if b then B else A)\<close>,
  \<open>S = (if b then A else {b})\<close>,
  \<open>(As :: nat set set) = (Bs :: real set set)\<close>,
  \<open>ptwo pq\<close>,
  \<open>NO_MATCH (Suc 0 :: int) n\<close>,
  \<open>NO_MATCH ((\<lambda>x. Suc x) :: nat \<Rightarrow> int) n\<close>,
  \<open>r \<in> A\<close>,
  \<open>A \<union> {r}\<close>,
  \<open>\<lambda>x. x x\<close>,
  \<open>b + 1\<close>,
  \<open>xs + ys\<close>,
  \<open>r mod 2 = 0\<close>,
  \<open>sqrt n mod 2 = 0\<close>,
  \<open>even r\<close>,
  \<open>c < 1\<close>,
  \<open>z < 1 \<and> P_complex z\<close>,
  \<open>nat (if b then r else 0)\<close>,
  \<open>P_int (if b then r else 0)\<close>,
  \<open>P_int (max r 0)\<close>,
  \<open>(if b then q else w) = c\<close>,
  \<open>q = w\<close>,
  \<open>(if b then q else r) = w\<close>,
  \<open>munits (H :: 'a monoid) = {} \<and> abelian H\<close>,
  \<open>\<forall>H. munits H = {} \<and> abelian H \<and> bounded H\<close>,
  \<open>abelian M\<close>,
  \<open>G = L\<close>,
  \<open>(if b then G else L) = R\<close>,
  \<open>x = [x]\<close>,
  \<open>sum f A = (\<Sum>x\<in>B. f x)\<close>,
  \<open>((\<lambda>x. x) :: real \<Rightarrow> nat)\<close>]
\<close>

end

typedecl l2
typedecl m1
typedecl m2
typedecl kk
typedecl tu
typedecl l0
typedecl pa
typedecl pb
typedecl qa
typedecl qb

consts
  l2m1 :: "l2 \<Rightarrow> m1"
  l2m2 :: "l2 \<Rightarrow> m2"
  kkm2 :: "kk \<Rightarrow> m2"
  l0tu :: "l0 \<Rightarrow> tu"
  l0m2 :: "l0 \<Rightarrow> m2"
  tum1 :: "tu \<Rightarrow> m1"
  on_tu :: "tu \<Rightarrow> bool"
  on_m2 :: "m2 \<Rightarrow> bool"
  qa2pa :: "qa \<Rightarrow> pa"
  qb2pb :: "qb \<Rightarrow> pb"
  fpa :: "pa \<Rightarrow> bool"
  fpb :: "pb \<Rightarrow> bool"
  cm2 :: "('a \<Rightarrow> bool) \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
  swap2 :: "('a \<times> 'b) list \<Rightarrow> 'c \<Rightarrow> 'b \<times> 'a"

declare [[coercion l2m1]] [[coercion l2m2]] [[coercion kkm2]] [[coercion l0tu]] [[coercion l0m2]]
  [[coercion tum1]] [[coercion qa2pa]] [[coercion qb2pb]]

context
  fixes q2 :: l2 and r2 :: kk and bb :: bool and r :: real and q :: rat and n :: nat
    and A :: "nat set" and i :: int and c :: complex and xs :: "'b list"
begin

ML_val \<open>
Prototype_Readings.compare_errors \<^context> "readings_errors_2.txt"
 [\<open>on_tu x \<and> (if bb then x else q2) = r2\<close>,
  \<open>on_tu x \<and> (if bb then x else q2) = r2 \<and> on_tu y\<close>,
  \<open>on_tu (ts ! 0) \<and> (if bb then ts ! 1 else q2) = r2\<close>,
  \<open>sqrt (ts ! 1) = 2 \<and> P_int (ts ! 0) \<and> on_tu y \<and> on_m2 y \<and> ts ! 2 = y\<close>,
  \<open>fpa x \<and> fpb x\<close>,
  \<open>fpa x \<and> fpb y \<and> x = y\<close>,
  \<open>fpa x \<and> fpb y \<and> x = z \<and> y = z\<close>,
  \<open>cm2 P_int r x\<close>,
  \<open>id q < id r\<close>,
  \<open>hd [q] < hd [r]\<close>,
  \<open>q < r\<close>,
  \<open>swap2 p p = p\<close>,
  \<open>f f\<close>,
  \<open>x = Some x\<close>,
  \<open>x = (x, n)\<close>,
  \<open>f (f x) = x\<close>,
  \<open>xs = x # x\<close>,
  \<open>\<lambda>g. g (g, g)\<close>,
  \<open>x < y \<and> P_complex x \<and> P_complex y\<close>,
  \<open>max z 0 = c\<close>,
  \<open>(THE z. z < 1) = c\<close>,
  \<open>sqrt (n mod r)\<close>,
  \<open>card A div 2 = r mod 3\<close>,
  \<open>\<lfloor>c\<rfloor>\<close>,
  \<open>{r..i} = A\<close>]
\<close>

end

typedecl point
typedecl 'a box
typedecl c3fl
typedecl 'a c3iv
typedecl c3tag
typedecl mid
typedecl other
typedecl topx

consts
  pt :: "point \<Rightarrow> point set"
  gq :: "point set \<Rightarrow> bool"
  cg :: "'a \<Rightarrow> ('a \<Rightarrow> bool) \<Rightarrow> bool"
  c3fl2r :: "c3fl \<Rightarrow> real"
  c3iv_of :: "c3fl \<Rightarrow> c3fl c3iv"
  c3in_r :: "real \<Rightarrow> c3fl c3iv \<Rightarrow> bool"
  c3in_i :: "'a \<Rightarrow> 'a c3iv \<Rightarrow> bool"
  c3tr :: "'a box \<Rightarrow> 'a"
  c3on_cbox :: "complex box \<Rightarrow> bool"
  c3tag2box :: "c3tag \<Rightarrow> complex box"
  m2b :: "mid \<Rightarrow> big"
  m2o :: "mid \<Rightarrow> other"
  b2t :: "big \<Rightarrow> topx"
  on_other :: "other \<Rightarrow> bool"
  pick :: "'a group \<Rightarrow> 'a \<Rightarrow> 'a"

declare [[coercion pt]] [[coercion c3fl2r]] [[coercion c3iv_of]] [[coercion c3tag2box]]
  [[coercion m2b]] [[coercion m2o]] [[coercion b2t]]

context
  fixes p :: point and c :: small and b :: bool and Gb :: "big group"
begin

ML_val \<open>
Prototype_Readings.compare_errors \<^context> "readings_errors_3.txt"
 [\<open>gq y \<and> cg (p::point) ((\<in>) y)\<close>,
  \<open>c3in_r a I \<and> c3in_i a I\<close>,
  \<open>c3tr A = (1::real) \<and> c3on_cbox A\<close>,
  \<open>on_other (id (if b then w else c))\<close>,
  \<open>on_other (id (pick H w)) \<and> H = Gb\<close>]
\<close>

end

end
