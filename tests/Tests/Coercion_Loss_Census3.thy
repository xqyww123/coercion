theory Coercion_Loss_Census3
  imports Coercion_Loss
begin

text \<open>The texts that the review of the fixes for the losses of census run 3 names for its step 0
  (MLML \<^verbatim>\<open>stage3/census3/review/REVIEW.md\<close>, section 4), one section and recorded file per
  group (P1 to P5 as the review numbers them).  Each was first recorded on the engine before the
  fixes (3586760).  A coercion declared here reaches every later section, so the sections of P3,
  whose coercions no other section needs, come last.\<close>


section \<open>C0's unification with a sorted parameter (P1)\<close>

text \<open>For P1, first recorded before it: the probe's texts of census class 1; the variants
  \<open>c3pr n \<and> \<dots>\<close> and \<open>ln n = 0 \<and> \<dots>\<close> of the review's concern p1 #1; the witness of its concern
  p2 #3.\<close>

class c3dst = fixes c3dst :: "'a \<Rightarrow> 'a \<Rightarrow> real"

instantiation real :: c3dst
begin
definition "c3dst (x::real) y = \<bar>x - y\<bar>"
instance ..
end

instantiation prod :: (c3dst, c3dst) c3dst
begin
definition "c3dst p q = c3dst (fst p) (fst q) + c3dst (snd p) (snd q)"
instance ..
end

typedecl c3tx
typedecl c3ty

consts
  c3code :: "int \<times> int \<Rightarrow> int \<times> int \<Rightarrow> int"
  c3pp :: "(int \<times> int) \<times> (int \<times> int)"
  c3cpp :: "(int \<times> int) \<times> (int \<times> int) \<Rightarrow> bool"
  c3pr :: "'a::normalization_semidom \<Rightarrow> bool"
  c3on_pt :: "int \<times> int \<Rightarrow> bool"
  c3r2tx :: "real \<Rightarrow> c3tx"
  c3tx2ty :: "c3tx \<Rightarrow> c3ty"
  c3wrap :: "'a \<Rightarrow> 'a cell"
  c3Tc :: "c3tx cell"

text \<open>For \<open>{e} = \<dots>\<close> and \<open>y = c3wrap x \<and> \<dots>\<close>.  They reach every section, and every text of this
  one: the probe read its first six texts without them.\<close>

declare [[coercion c3r2tx]] [[coercion c3tx2ty]]

context
  fixes p0 :: "int \<times> int" and e :: c3tx
begin

ML_val \<open>
Prototype_Readings.compare_all \<^context> "readings_census3_sorts.txt"
 [\<open>x powr i = 1 \<and> nat i = 2\<close>,
  \<open>c3dst c d < 1 \<and> c3on_pt c \<and> c3on_pt d\<close>,
  \<open>let (c0, c1) = c3pp in c3dst c0 c1 < 1 \<and> c3cpp (c0, c1)\<close>,
  \<open>let c = c3pp in c3dst (fst c) (snd c) < 1 \<and> c3cpp c\<close>,
  \<open>n \<noteq> 0 \<Longrightarrow> \<bar>(\<Sum>p | c3pr p \<and> p \<le> n. ln p / of_nat p) - ln n\<bar> \<le> 7\<close>,
  \<open>c3dst p0 p1 = sqrt (c3code p0 p1)\<close>,
  \<open>{e} = \<Union>{{x} |x. x \<in> \<rat>}\<close>,
  \<open>c3pr n \<and> ln n = 0 \<and> n = (k::nat)\<close>,
  \<open>c3pr n \<and> ln n = 0 \<and> id n = (k::nat)\<close>,
  \<open>ln n = 0 \<and> n \<le> (k::nat)\<close>,
  \<open>y = c3wrap x \<and> x \<in> \<rat> \<and> y = c3Tc\<close>]
\<close>

end


section \<open>A first-use type whose invariant argument clashes (P2)\<close>

text \<open>For P2 (b) and its reach (concern p2 #2), first recorded before it: the probe's texts of
  census class 2, and the three neighbours with a parameter between the scalar and its bound, on
  the declarations of the section "Parameters inside headed bounds" of \<open>Coercion_Loss\<close>.\<close>

context
  fixes r :: real and n :: nat
begin

ML_val \<open>
Prototype_Readings.compare_all \<^context> "readings_census3_invariant.txt"
 [\<open>y = csmult r Cc\<close>,
  \<open>y = csmult (r * \<i>) unit_cell\<close>,
  \<open>y = id (csmult r Cc)\<close>,
  \<open>y = csmult (pick2 n r) unit_cell\<close>,
  \<open>y = id (csmult (pick2 n r) unit_cell)\<close>]
\<close>

end


section \<open>The least head at a first use that gives only a sort (the guard)\<close>

text \<open>For the guard of concern p1 #2, part of the check of P1, first recorded before it: \<open>S\<close> is
  typed only by \<open>S = A\<close>, so the first use of \<open>x\<close> gives only the sort of \<open>ln\<close>, while its slot has
  the typed lower bound \<open>nat\<close>.\<close>

context
  fixes A :: "nat set"
begin

ML_val \<open>
Prototype_Readings.compare_all \<^context> "readings_census3_guard.txt"
 [\<open>(\<forall>x\<in>S. ln (x - 1) = 0) \<and> S = A\<close>]
\<close>

end


section \<open>Pattern binders (P5)\<close>

text \<open>For P5, first recorded before it: the pattern binders of the defense against concern p1 #3
  (its section 5), a nested pattern, and a control whose range is a \<open>Collect\<close>.  The context has
  coercions into \<open>fun\<close>.\<close>

context
  fixes np :: "nat \<times> nat" and npp :: "(nat \<times> nat) \<times> nat" and nps :: "(nat \<times> nat) list"
    and B2 :: "(nat \<times> nat) set" and A :: "nat set"
begin

ML_val \<open>
Prototype_Readings.compare_all \<^context> "readings_census3_patterns.txt"
 [\<open>let (x, z) = np in x \<le> m \<and> sqrt m = 2\<close>,
  \<open>\<forall>(x, z)\<in>B2. sqrt x > 0 \<and> x \<le> m\<close>,
  \<open>map (\<lambda>(x, z). sqrt (x - z)) nps\<close>,
  \<open>\<Sum>(x, z)\<in>B2. sqrt (x - 1)\<close>,
  \<open>let ((x, y), z) = npp in x \<le> m \<and> sqrt m = 2\<close>,
  \<open>\<Sum>x | x \<in> A. sqrt (x - 1)\<close>,
  \<open>map (\<lambda>(a, b). a \<le> m \<and> ln m = 0) nps\<close>,
  \<open>map (case_prod (\<lambda>a b. a \<le> m \<and> ln m = 0)) nps\<close>]
\<close>

end


section \<open>A type carried across a clash inside a typed subterm (P2 (a))\<close>

text \<open>The witnesses for P2 (a), which the review does not adopt and reports to the owner as
  information (concerns p2 #1 and p2 #4), first recorded on the engine before the fixes.  Until
  the redesign the first and the third gave \<open>x :: real\<close>; under its Rule 2 (b) all four read as
  stock.\<close>

context
  fixes r :: real and f :: "real set \<Rightarrow> bool"
begin

ML_val \<open>
Prototype_Readings.compare_all \<^context> "readings_census3_same_type.txt"
 [\<open>x * (r * \<i>) = 0\<close>,
  \<open>x * (\<i> * r) = 0\<close>,
  \<open>csmult x (csmult r Cc) = Cc\<close>,
  \<open>y \<in> A \<and> y \<le> card B \<and> f A\<close>]
\<close>

end


section \<open>Parameters inside headed bounds, the P7 gap (P3)\<close>

text \<open>For P3, first recorded before it: the probe's texts of census class 3 and its \<open>pick2\<close> text,
  the shape of L041 with a second scalar (concern p3 #2), and the example in C2 of concern p3 #4
  with its control.\<close>

typedecl c3fl
typedecl 'a c3iv
typedecl c3tag

consts
  c3bmap :: "('a \<Rightarrow> 'b) \<Rightarrow> 'a box \<Rightarrow> 'b box"
  c3fl2r :: "c3fl \<Rightarrow> real"
  c3iv_of :: "c3fl \<Rightarrow> c3fl c3iv"
  c3in_r :: "real \<Rightarrow> c3fl c3iv \<Rightarrow> bool"
  c3in_i :: "'a \<Rightarrow> 'a c3iv \<Rightarrow> bool"
  c3tr :: "'a box \<Rightarrow> 'a"
  c3on_cbox :: "complex box \<Rightarrow> bool"
  c3tag2box :: "c3tag \<Rightarrow> complex box"
  c3on_real :: "real \<Rightarrow> bool"
  c3on_nbox :: "nat box \<Rightarrow> bool"

text \<open>They reach this section and the next.\<close>

declare [[coercion c3fl2r]] [[coercion c3iv_of]] [[coercion c3tag2box]]

context
  fixes r :: real and n :: nat and q :: rat and bi :: "int box" and rb :: "real box"
    and g :: "real \<Rightarrow> nat"
begin

ML_val \<open>
Prototype_Readings.compare_all \<^context> "readings_census3_rounds.txt"
 [\<open>bi = sbox {n}\<close>,
  \<open>sbox {r} = sbox {n}\<close>,
  \<open>rb = c3bmap g rb\<close>,
  \<open>Cc = pick2 (csmult q unit_cell) unit_cell\<close>,
  \<open>pick2 (csmult (4::nat) unit_cell) (id Cc) = csmult (4::nat) unit_cell\<close>,
  \<open>c3in_r a I \<and> c3in_i a I\<close>,
  \<open>c3tr A = (1::real) \<and> c3on_cbox A\<close>,
  \<open>c3on_real x \<and> x = unbox M \<and> c3on_nbox M\<close>,
  \<open>c3on_real x \<and> x = (k::nat)\<close>]
\<close>

end


section \<open>A head set that shrinks after its parameter is judged (P3)\<close>

text \<open>The parameter of \<open>M\<close> is ready in C2 with the head \<open>c3hb\<close> in its head set; the round of C1
  that gives the instance of \<open>=\<close> the type \<open>c3hs2\<close> shrinks that head set to \<open>c3hs\<close>, and only a new
  judgment of the parameter removes it from the ready set's record of the parameters whose
  heads include one with type arguments (plan 7.6, the maintained data; T14 (b)).\<close>

typedecl 'a c3hb
typedecl c3hs
typedecl c3hs2
typedecl c3hs3

consts
  c3hs_to_hb :: "c3hs \<Rightarrow> nat c3hb"
  c3hs_to_hs2 :: "c3hs \<Rightarrow> c3hs2"
  c3hs2_to_hs3 :: "c3hs2 \<Rightarrow> c3hs3"
  c3on_hb :: "nat c3hb \<Rightarrow> bool"
  c3hv :: c3hs2

declare [[coercion c3hs_to_hb]] [[coercion c3hs_to_hs2]] [[coercion c3hs2_to_hs3]]

ML_val \<open>
Prototype_Readings.compare_all \<^context> "readings_census3_rejudge.txt"
 [\<open>M = c3hv \<and> c3on_hb M\<close>]
\<close>

end
