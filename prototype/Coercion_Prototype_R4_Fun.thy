theory Coercion_Prototype_R4_Fun
  imports Coercion_Prototype_Test2
begin

context
  fixes Ms :: "'a msr set" and A :: "'a set" and n0 :: nat and x7 :: 'a
    and A1 :: "('r, 'v) mdl" and A2 :: "('r, 'w) mdl" and G0 :: "'r grpx"
begin
ML_val \<open>
Prototype_Readings.compare_all \<^context> "readings_r4_fun.txt"
 [\<open>\<forall>M\<in>Ms. M A = n0\<close>,
  \<open>f1 (f1, f1)\<close>, \<open>f1 f1\<close>, \<open>x3 = [x3]\<close>, \<open>x7 = [x7]\<close>,
  \<open>[G0, A1, A2]\<close>, \<open>[A1, A2, G0]\<close>]
\<close>
end

typedecl tc
typedecl te
typedecl tr
typedecl u1
typedecl u2
consts
  tr2c :: "tr \<Rightarrow> tc"
  tr2e :: "tr \<Rightarrow> te"
  fc :: "tc \<Rightarrow> bool"
  fe :: "te \<Rightarrow> bool"
  tc2u :: "tc \<Rightarrow> u1"
  te2u :: "te \<Rightarrow> u2"
declare [[coercion tr2c, xcoercion tr2c]]
declare [[coercion tr2e, xcoercion tr2e]]

ML_val \<open>Prototype_Readings.compare_all \<^context> "readings_r4_conflict_c2.txt" [\<open>fc x8 \<and> fe y8 \<and> x8 = y8\<close>]\<close>

declare [[coercion tc2u, xcoercion tc2u]]
declare [[coercion te2u, xcoercion te2u]]

ML_val \<open>Prototype_Readings.compare_all \<^context> "readings_r4_conflict_c2_late.txt" [\<open>fc x8 \<and> fe y8 \<and> x8 = y8\<close>]\<close>

typedecl ra
typedecl re
typedecl cc0
typedecl k1
typedecl k2
consts
  ra2c :: "ra \<Rightarrow> cc0"
  re2c :: "re \<Rightarrow> cc0"
  k1ra :: "k1 \<Rightarrow> ra"
  k2re :: "k2 \<Rightarrow> re"
declare [[coercion ra2c, xcoercion ra2c]]
declare [[coercion re2c, xcoercion re2c]]
declare [[coercion k1ra, xcoercion k1ra]]
declare [[coercion k2re, xcoercion k2re]]

context fixes a :: ra and b :: re
begin
ML_val \<open>Prototype_Readings.compare_all \<^context> "readings_r4_conflict_c1.txt" [\<open>x9 = a \<and> x9 = b\<close>, \<open>x9 = b \<and> x9 = a\<close>]\<close>
end

consts t2s :: "tiny \<Rightarrow> small"
declare [[coercion t2s, xcoercion t2s]]

context fixes c :: small and m :: mid and t :: tiny
begin
ML_val \<open>
Prototype_Readings.compare_all \<^context> "readings_r4_t2s.txt"
 [\<open>w = c \<and> on_other w\<close>,
  \<open>id w = c \<and> on_other w\<close>,
  \<open>p3 = c \<and> p3 = m \<and> on_other p3\<close>]
\<close>
end

typedecl m0
consts m0m :: "m0 \<Rightarrow> mid"
declare [[coercion m0m, xcoercion m0m]]

context fixes m :: mid and t :: tiny
begin
ML_val \<open>Prototype_Readings.compare_all \<^context> "readings_r4_headset.txt" [\<open>y3 = m \<and> y3 = id t\<close>]\<close>
end

typedecl 'a ogrp
consts o2g :: "'a ogrp \<Rightarrow> 'a grp"
declare [[coercion o2g, xcoercion o2g]]

context fixes K :: "'a grp"
begin
ML_val \<open>
Prototype_Readings.compare_all \<^context> "readings_r4_o2g.txt"
 [\<open>\<forall>H. units (id H) = {} \<longrightarrow> H = K\<close>,
  \<open>\<forall>H. H = K \<longrightarrow> units (id H) = {}\<close>]
\<close>
end

end
