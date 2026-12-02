theory Coercion_Prototype_R4_CM
  imports Coercion_Prototype_Test
begin

consts
  gl :: "'b list \<Rightarrow> 'b \<Rightarrow> bool"
  c0 :: nat

context
  fixes G K :: "'a grp" and M :: "'a mon" and x :: 'a and S :: "'a grp set"
    and Gs :: "'a grp list" and P_int :: "int \<Rightarrow> bool" and q :: rat and r :: real
    and ff :: "('a grp \<Rightarrow> bool) \<Rightarrow> bool" and n0 n1 n2 :: nat and z0 :: real
    and cc :: complex and i :: int and g0 :: "nat \<Rightarrow> real"
begin

ML_val \<open>
Prototype_Readings.compare_all \<^context> "readings_r4_cm.txt"
 [\<open>\<forall>H\<in>S. units (H :: 'a mon) = {}\<close>,
  \<open>map (\<lambda>H :: 'a mon. units H = {}) Gs\<close>,
  \<open>ff (\<lambda>H. units H = {} \<longrightarrow> H = K)\<close>,
  \<open>ff (\<lambda>H :: 'a mon. units H = {})\<close>,
  \<open>\<forall>H. is_grp H \<and> x \<in> units H\<close>,
  \<open>is_grp G' \<and> x \<in> units G'\<close>,
  \<open>x2 = r \<and> x2 = q\<close>,
  \<open>0 < sqrt (hd ns - 1) \<and> P_int (hd ns)\<close>,
  \<open>0 < sqrt (the_elem A0 - 1) \<and> P_int (the_elem A0)\<close>,
  \<open>(xs1 :: real list) \<noteq> [] \<and> gl xs1 cc\<close>,
  \<open>(x5::real) \<ge> 0 \<Longrightarrow> x5 \<le> card A \<Longrightarrow> sqrt x5 \<le> sqrt (card A)\<close>,
  \<open>\<forall>x6. (x6::real) \<ge> 0 \<longrightarrow> x6 \<le> card A\<close>,
  \<open>\<forall>H. units (H :: 'a mon) = {} \<and> is_grp H\<close>,
  \<open>\<forall>n::nat. sqrt n \<le> n - 1 \<and> 0 < Suc n\<close>,
  \<open>((\<lambda>n. n - 1) :: nat \<Rightarrow> real) = g0\<close>,
  \<open>1 + 1 + 1 + 1 + i \<le> r\<close>,
  \<open>[r, n1, n2]\<close>, \<open>[n1, n2, r]\<close>, \<open>[n1, r, n2]\<close>,
  \<open>[r, n1, y7]\<close>, \<open>[y7, r, n1]\<close>,
  \<open>[G, M, G]\<close>, \<open>[M, G, M]\<close>]
\<close>

ML_val \<open>
Prototype_Readings.compare_batch \<^context> "readings_r4_batch.txt"
 [\<open>units (id G) = {}\<close>, \<open>inverse n0 = z0\<close>]
\<close>

ML_val \<open>
Prototype_Readings.position_types \<^context> "readings_r4_positions.txt"
 [\<open>\<lambda>H :: 'a grp. units H\<close>, \<open>((\<lambda>x9. x9 + 1) :: nat \<Rightarrow> real)\<close>]
\<close>

end

context
  fixes ns :: "int list" and A0 :: "int set" and P_int :: "int \<Rightarrow> bool"
begin
ML_val \<open>
Prototype_Readings.compare_all \<^context> "readings_r4_cm_p6.txt"
 [\<open>0 < sqrt (hd ns - 1) \<and> P_int (hd ns)\<close>,
  \<open>0 < sqrt (the_elem A0 - 1) \<and> P_int (the_elem A0)\<close>]
\<close>
end

notepad
begin
  fix P_int :: "int \<Rightarrow> bool"
  let ?x = "1"
  ML_val \<open>Prototype_Readings.compare_all \<^context> "readings_r4_bind.txt" [\<open>0 < sqrt (n - ?x) \<and> P_int n\<close>]\<close>
  fix n3 :: int
  ML_val \<open>Prototype_Readings.compare_all \<^context> "readings_r4_bind_declared.txt" [\<open>0 < sqrt (n3 - ?x) \<and> P_int n3\<close>]\<close>
end

definition f_stock :: "real \<Rightarrow> real" where "f_stock (x::real) = x + c0"
declare [[coercion_prototype]]
definition f_new :: "real \<Rightarrow> real" where "f_new (x::real) = x + c0"
declare [[coercion_prototype = false]]
ML_val \<open>
Prototype_Readings.check_lines \<^context> "readings_r4_definition.txt"
 (map (Syntax.string_of_term \<^context> o Thm.prop_of) [@{thm f_stock_def}, @{thm f_new_def}])
\<close>

end
