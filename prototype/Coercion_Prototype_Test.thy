theory Coercion_Prototype_Test
  imports Coercion_Prototype
begin

text \<open>Readings of the prototype against stock, on the texts of section 9 of the plan.
  Type constructors with views between them: \<open>'a mon\<close>, \<open>'a grp\<close>, \<open>'a rng\<close> with the views \<open>g2m\<close>,
  \<open>r2m\<close>.\<close>

typedecl 'a mon
typedecl 'a grp
typedecl 'a rng
typedecl small
typedecl big

consts
  g2m :: "'a grp \<Rightarrow> 'a mon"
  r2m :: "'a rng \<Rightarrow> 'a mon"
  units :: "'a mon \<Rightarrow> 'a set"
  is_grp :: "'a grp \<Rightarrow> bool"
  s2b :: "small \<Rightarrow> big"
  on_big :: "big \<Rightarrow> bool"
  on_small :: "small \<Rightarrow> bool"

declare [[coercion g2m, xcoercion g2m]]
declare [[coercion r2m, xcoercion r2m]]
declare [[coercion s2b, xcoercion s2b]]

ML_file \<open>prototype_readings.ML\<close>

context
  fixes G K :: "'a grp" and M :: "'a mon" and x :: 'a and b :: bool and S :: "'a grp set"
    and R :: "'a rng" and P_int :: "int \<Rightarrow> bool" and i :: int and q :: rat and r :: real
    and f :: "complex \<Rightarrow> bool" and c :: small and xs :: "'b list"
begin

ML_val \<open>
Prototype_Readings.compare_all \<^context> "readings_1.txt"
 [\<open>\<forall>H :: 'a grp. x \<in> units H \<and> is_grp H\<close>,
  \<open>\<lambda>H :: 'a grp. units H\<close>,
  \<open>\<forall>H :: 'a grp. units H = {} \<longrightarrow> H = G\<close>,
  \<open>\<forall>n::nat. sqrt n \<le> n - 1\<close>,
  \<open>\<forall>H. x \<in> units H \<and> is_grp H\<close>,
  \<open>x \<in> units G' \<and> is_grp G'\<close>,
  \<open>M = G\<close>,
  \<open>G = M\<close>,
  \<open>if b then M else G\<close>,
  \<open>if b then G else M\<close>,
  \<open>M = id G\<close>,
  \<open>id G = M\<close>,
  \<open>units (if b then G else M)\<close>,
  \<open>[M, G]\<close>,
  \<open>[G, M]\<close>,
  \<open>{M, G}\<close>,
  \<open>map units [G]\<close>,
  \<open>units ` {G}\<close>,
  \<open>\<forall>H\<in>S. units H = {} \<longrightarrow> H = K\<close>,
  \<open>\<forall>H. units (id H) = {} \<longrightarrow> H = K\<close>,
  \<open>\<forall>H. H = K \<longrightarrow> units (id H) = {}\<close>,
  \<open>is_grp R\<close>]
\<close>

ML_val \<open>
Prototype_Readings.compare_all \<^context> "readings_2.txt"
 [\<open>(x1::real) = 2 \<and> x1 \<le> card A\<close>,
  \<open>x1 \<le> card A \<and> (x1::real) = 2\<close>,
  \<open>sqrt y = 2 \<and> y \<le> card A\<close>,
  \<open>y \<le> card A \<and> sqrt y = 2\<close>,
  \<open>0 < sqrt (n - 1) \<and> P_int n\<close>,
  \<open>P_int n \<and> 0 < sqrt (n - 1)\<close>,
  \<open>0 < sqrt (n div 2) \<and> P_int n\<close>,
  \<open>(k::int) < length xs \<Longrightarrow> xs ! k = y1\<close>,
  \<open>n < length xs \<and> (n::real) / 2 < 1\<close>,
  \<open>i = inverse 2\<close>,
  \<open>x2 = q \<and> x2 = r\<close>,
  \<open>x2 = q \<and> x2 = r + 0\<close>,
  \<open>x2 = q + 0 \<and> x2 = r\<close>,
  \<open>z < 1 \<and> f z\<close>,
  \<open>\<forall>n :: small. on_big n \<longrightarrow> n = c\<close>,
  \<open>\<forall>H. on_big (id H) \<longrightarrow> H = c\<close>,
  \<open>map g ns\<close>,
  \<open>(xs1 :: real list) \<noteq> [] \<and> hd xs1 \<le> card A\<close>]
\<close>

end

end
