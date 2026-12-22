theory Coercion_Prototype_Test2
  imports Coercion_Prototype_Test
begin

text \<open>More texts of section 9 of the plan: condition 3 and fit trials on heads without arguments,
  a view that drops a type argument, sorts, and (last, because it changes every later reading)
  coercions into \<open>fun\<close>.\<close>

typedecl mid
typedecl other
typedecl tiny
typedecl l1 typedecl l2 typedecl m1 typedecl m2 typedecl kk
typedecl ('a, 'b) mdl
typedecl 'a grpx
typedecl tb typedecl ts typedecl tt typedecl tk

class cl
instance tk :: cl ..
instance tt :: cl ..

consts
  m2b :: "mid \<Rightarrow> big"
  m2o :: "mid \<Rightarrow> other"
  on_other :: "other \<Rightarrow> bool"
  l1m1 :: "l1 \<Rightarrow> m1" l1m2 :: "l1 \<Rightarrow> m2" l2m1 :: "l2 \<Rightarrow> m1" l2m2 :: "l2 \<Rightarrow> m2"
  kkm2 :: "kk \<Rightarrow> m2"
  mg :: "('a, 'b) mdl \<Rightarrow> 'a grpx"
  b2s :: "tb \<Rightarrow> ts" b2t :: "tb \<Rightarrow> tt" k2s :: "tk \<Rightarrow> ts"
  Q :: "'a::cl \<Rightarrow> 'a"
  on_s :: "ts \<Rightarrow> bool"

declare [[coercion m2b]]
declare [[coercion m2o]]
declare [[coercion l1m1]]
declare [[coercion l1m2]]
declare [[coercion l2m1]]
declare [[coercion l2m2]]
declare [[coercion kkm2]]
declare [[coercion mg]]
declare [[coercion b2s]]
declare [[coercion b2t]]
declare [[coercion k2s]]

context
  fixes c :: small and p :: l1 and q2 :: l2 and r2 :: kk and b :: bool
    and A1 :: "('r, 'v) mdl" and A2 :: "('r, 'w) mdl" and G0 M0 :: "'r grpx"
    and g :: "real \<Rightarrow> real" and ns :: "nat list" and y :: int and K :: "'a grp" and R :: "'a rng"
    and Gs :: "'a grp list"
begin

ML_val \<open>
Prototype_Readings.compare_all \<^context> "readings_3.txt"
 [\<open>w = c \<and> on_other w\<close>,
  \<open>(if b then p else q2) = r2\<close>,
  \<open>on_s (Q x)\<close>,
  \<open>A1 = A2\<close>,
  \<open>[G0, A1, A2]\<close>,
  \<open>[A1, A2, G0]\<close>,
  \<open>M = A1 \<and> M = A2\<close>,
  \<open>M0 = A1 \<and> M0 = A2\<close>,
  \<open>H = K \<and> H = R\<close>,
  \<open>map g ns\<close>,
  \<open>(y::int)^2 mod (p1::nat) = 0 \<Longrightarrow> even (p1::int) \<Longrightarrow> y < p1\<close>,
  \<open>even (p1::int) \<Longrightarrow> (y::int)^2 mod (p1::nat) = 0 \<Longrightarrow> y < p1\<close>,
  \<open>let H = K in units H = {} \<longrightarrow> H = K\<close>,
  \<open>map (\<lambda>H. units H = {} \<longrightarrow> H = K) Gs\<close>,
  \<open>(\<lambda>H. units H = {} \<longrightarrow> H = K) K\<close>,
  \<open>case ns of [] \<Rightarrow> (0::real) | n # _ \<Rightarrow> n\<close>,
  \<open>\<forall>H\<in>S. units (H :: 'a mon) = {}\<close>,
  \<open>units (H :: 'a mon) = {} \<and> is_grp H\<close>]
\<close>

end

typedecl 'a msr
typedecl ('a, 'b) hom
consts
  em :: "'a msr \<Rightarrow> 'a set \<Rightarrow> real"
  hom_app :: "('a, 'b) hom \<Rightarrow> 'a \<Rightarrow> 'b"
  is_hom :: "('a::times, 'b::times) hom \<Rightarrow> bool"

declare [[coercion em]]
declare [[coercion hom_app]]

context
  fixes Ms :: "'a msr set" and N :: "'a msr" and A :: "'a set" and Ml :: "'a msr list"
    and K :: "'a grp" and S :: "'a grp set"
begin

ML_val \<open>
Prototype_Readings.compare_all \<^context> "readings_4.txt"
 [\<open>\<forall>M\<in>Ms. M A = 0 \<longrightarrow> M = N\<close>,
  \<open>M1 A = 0 \<and> M1 \<in> Ms\<close>,
  \<open>M1 \<in> Ms \<and> M1 A = 0\<close>,
  \<open>map (\<lambda>M. (M A, M)) Ml\<close>,
  \<open>is_hom h \<Longrightarrow> h (x * y) = h x * h y\<close>,
  \<open>h (x * y) = h x * h y \<Longrightarrow> is_hom h\<close>,
  \<open>f1 f1\<close>,
  \<open>x3 = [x3]\<close>,
  \<open>\<forall>H\<in>S. units H = {} \<longrightarrow> H = K\<close>,
  \<open>\<forall>n::nat. sqrt n \<le> n - 1\<close>,
  \<open>sqrt y1 = 2 \<and> y1 \<le> card B\<close>]
\<close>

text \<open>The whole texts of errors (section 12) where a coercion into \<open>fun\<close> exists: an operator that
  has no coercion to a function type, written and through its waiting obligation (F7), printed at
  its own type; a coerced operator at the type it is used at (\<open>N (r::real)\<close>), and at its own type
  at a place found from its own point (\<open>nat (N A)\<close>).\<close>

ML_val \<open>
Prototype_Readings.compare_errors \<^context> "readings_errors_fun.txt"
 [\<open>(n::nat) m\<close>,
  \<open>f (n::nat) \<and> f = (r::real)\<close>,
  \<open>f (n::nat) \<and> f\<close>,
  \<open>N (r::real)\<close>,
  \<open>nat (N A)\<close>]
\<close>

end

end
