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

text \<open>A definition read by stock, the default (10.2): the assertion after it checks the shipped
  default (a build under \<open>coercion_legacy = false\<close> fails here).
  \<open>Coercion_Prototype_R4_Definition\<close> reads the same one by the engine.  The tests above set
  \<open>coercion_legacy\<close> on each reading themselves.\<close>

definition f_stock :: "real \<Rightarrow> real" where "f_stock (x::real) = x + c0"

ML_val \<open>\<^assert> (Config.get \<^context> Coercion_Inference.coercion_legacy)\<close>

text \<open>The switch is also an attribute (plan, section 1 item 43).  In a context block and in a proof
  it holds there only.  The reading of a text that the two inferences read differently follows
  it: \<open>k :: int\<close> for the original, \<open>k :: real\<close> for the engine.  A declaration at the top of a
  theory is not tested here: it holds in the theories that import this one, and its value, even
  \<open>true\<close>, would take precedence over their header option (\<open>Coercion_Prototype_R4_Definition\<close>).\<close>

ML \<open>
fun t43_reads legacy ctxt =
  let
    val src = \<open>2 * pi * k = (r::real) \<and> k \<in> {- int (m0::nat)..int m0}\<close>;
    fun reading ctxt' = Syntax.read_term ctxt' (Syntax.implode_input src);
    fun under b = reading (Config.put Coercion_Inference.coercion_legacy b ctxt);
  in
    \<^assert> (Config.get ctxt Coercion_Inference.coercion_legacy = legacy);
    \<^assert> (reading ctxt = under legacy andalso reading ctxt <> under (not legacy))
  end;
\<close>

ML_val \<open>t43_reads true \<^context>\<close>

context notes [[coercion_legacy = false]]
begin
ML_val \<open>t43_reads false \<^context>\<close>
end

ML_val \<open>t43_reads true \<^context>\<close>

lemma True
  using [[coercion_legacy = false]]
  ML_val \<open>t43_reads false \<^context>\<close>
  by simp

ML_val \<open>t43_reads true \<^context>\<close>

end
