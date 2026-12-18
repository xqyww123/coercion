theory Coercion_Redesign_Mechanism
  imports Coercion_Redesign6
begin

text \<open>Texts that decide the rules by which first use types an untyped variable (the pass, C0 by
  its test, no check after its steps), from the probes of the redesign: each list is read with
  the switch \<open>Coercion_Inference.first_use\<close> on, under every setting of the solver, and compared
  with its record \<open>readings_redesign_mech_k.first_use.txt\<close>.  Where the order of operands is the
  point, both orders are texts of their own.\<close>

text \<open>The texts of review 6 (MLML \<^verbatim>\<open>stage3/redesign/production/review6/JUDGE.md\<close>, Part E:
  E1, E2 and the limits of E4 item 6), and texts of further rules of
  \<^verbatim>\<open>stage3/redesign/DECISION.md\<close> 1.1.\<close>

consts
  c7 :: "('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> ('a \<Rightarrow> bool) \<Rightarrow> bool"
  rel2 :: "'a \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> bool"
  c13 :: "'a \<times> 'b \<times> 'a \<times> 'b \<Rightarrow> 'a \<Rightarrow> bool"
  c10 :: "'b \<times> ('a \<Rightarrow> bool) \<times> 'b \<Rightarrow> 'b \<Rightarrow> bool"
  c6sz :: "'a::size \<Rightarrow> 'a \<times> 'a \<Rightarrow> bool"
  on_int :: "int \<Rightarrow> bool"
  cm2 :: "('a \<Rightarrow> bool) \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
  fsum :: "(nat \<Rightarrow> real) \<Rightarrow> real"

context
  fixes n0 m0 n1 n2 :: nat and i0 :: int and r :: real and c :: complex and bb :: bool
    and ns :: "nat list" and rs :: "real list" and nb :: "nat box" and rb :: "real box"
    and oo :: "nat option" and An :: "nat set"
begin

text \<open>E1: each text in several orders of its elements or operands.\<close>

ML_val \<open>
Prototype_Readings.compare_all (Prototype_Readings.first_use_only \<^context>)
  "readings_redesign_mech_1.txt"
 [\<open>S = {[r], [x], [n0]}\<close>,
  \<open>S = {[x], [n0], [r]}\<close>,
  \<open>S = {[n0], [r], [x]}\<close>,
  \<open>S = {Some r, Some x, Some n0}\<close>,
  \<open>S = {Some x, Some n0, Some r}\<close>,
  \<open>S = {(r, m0), (x, m0), (n0, m0)}\<close>,
  \<open>S = {(x, m0), (n0, m0), (r, m0)}\<close>,
  \<open>S = {rs, [x], ns}\<close>,
  \<open>S = {[x], ns, rs}\<close>,
  \<open>S = {r, x, n0}\<close>,
  \<open>S = {x, n0, r}\<close>,
  \<open>{[x], ns} = {rs}\<close>,
  \<open>{ns, [x]} = {rs}\<close>,
  \<open>{rs} = {[x], ns}\<close>,
  \<open>{(x, n0), (m0, n1)} = {(r, n2)}\<close>,
  \<open>{(m0, n1), (x, n0)} = {(r, n2)}\<close>,
  \<open>{(n1, n0)} \<union> {(y, y)} = {(r, n2)}\<close>,
  \<open>{(y, y)} \<union> {(n1, n0)} = {(r, n2)}\<close>,
  \<open>{(n1, n0)} \<union> {(y, y)} = {(n2, r)}\<close>,
  \<open>{(y, y)} \<union> {(n1, n0)} = {(n2, r)}\<close>,
  \<open>({(x, n0)} \<union> Id) \<union> {(m0, r)} = S\<close>,
  \<open>({(m0, r)} \<union> {(x, n0)}) \<union> Id = S\<close>,
  \<open>{(m0, r)} \<union> (Id \<union> {(x, n0)}) = S\<close>,
  \<open>even y \<and> S = {y + r, r, x}\<close>,
  \<open>even y \<and> S = {r, y + r, x}\<close>,
  \<open>even y \<and> S = {x, r, y + r}\<close>,
  \<open>S = {xs, nb, rs}\<close>,
  \<open>S = {xs, rs, nb}\<close>,
  \<open>S = {rs, nb, xs}\<close>]
\<close>

text \<open>E2: texts in both orders.\<close>

ML_val \<open>
Prototype_Readings.compare_all (Prototype_Readings.first_use_only \<^context>)
  "readings_redesign_mech_2.txt"
 [\<open>c5pp (n0, x + 1) r\<close>,
  \<open>c5pp (x + 1, n0) r\<close>,
  \<open>c5pp (ns, [x + 1]) rs\<close>,
  \<open>c5pp ([x + 1], ns) rs\<close>,
  \<open>c5pp (on_real, (=) y) c3fn\<close>,
  \<open>c5pp ((=) y, on_real) c3fn\<close>,
  \<open>c7 (rel2 x) on_int\<close>,
  \<open>c5pp ((r, n0), (y, y)) z\<close>,
  \<open>c5pp ((y, y), (r, n0)) z\<close>,
  \<open>c5pp ((x, n0), (y, y)) (r, m0)\<close>,
  \<open>c5pp ((y, y), (x, n0)) (r, m0)\<close>,
  \<open>c13 (y, y, n0, m0) r\<close>,
  \<open>c13 (n0, m0, y, y) r\<close>,
  \<open>c10 (n0, (=) x, x) r\<close>,
  \<open>c10 (x, (=) x, n0) r\<close>,
  \<open>(r, x) = (x, n0)\<close>,
  \<open>(x, r) = (n0, x)\<close>,
  \<open>c6ab x (n0, x) r\<close>,
  \<open>c6ba x (x, n0) r\<close>,
  \<open>x mod 2 = 0 \<and> c6ba x (x, n0) i0\<close>,
  \<open>x mod 2 = 0 \<and> c6ab x (n0, x) i0\<close>,
  \<open>c6ar x (x, x) c\<close>,
  \<open>c6ar x (n0, x) c\<close>,
  \<open>c6ra x (x, n0) c\<close>,
  \<open>{(n0, x), (x, y)} = {(r, m0)}\<close>,
  \<open>{(x, n0), (y, x)} = {(m0, r)}\<close>,
  \<open>{(n0, x)} \<union> {(y, y)} = {(r, m0)}\<close>,
  \<open>{(y, y)} \<union> {(n0, x)} = {(r, m0)}\<close>,
  \<open>{(x, n0)} \<union> Id = {(m0, r)}\<close>,
  \<open>Id \<union> {(x, n0)} = {(m0, r)}\<close>,
  \<open>{(x, n0), (u, z)} O {(r, y)}\<close>,
  \<open>{(y, r)} O {(n0, x), (z, u)}\<close>,
  \<open>x mod 2 = 0 \<and> r = x \<and> i0 = x \<and> x \<le> n0\<close>,
  \<open>x mod 2 = 0 \<and> x = r \<and> i0 = x \<and> x \<le> n0\<close>,
  \<open>even x \<and> z = r + x \<and> i0 = x \<and> x \<le> n0\<close>,
  \<open>even x \<and> z = x + r \<and> i0 = x \<and> x \<le> n0\<close>,
  \<open>even y \<and> c6aa n0 (m0, y + r)\<close>,
  \<open>even y \<and> c6aa n0 (y + r, m0)\<close>,
  \<open>c6aa nb (xs, rs)\<close>,
  \<open>c6aa nb (rs, xs)\<close>,
  \<open>c6sz nb (xs, rs)\<close>]
\<close>

text \<open>The limits that review 6 states (E4 item 6, and item 7's example).\<close>

ML_val \<open>
Prototype_Readings.compare_all (Prototype_Readings.first_use_only \<^context>)
  "readings_redesign_mech_3.txt"
 [\<open>(on_int, n0) = ((=) x, x)\<close>,
  \<open>((=) x, x) = (on_int, n0)\<close>,
  \<open>S = {y, x, r, x + n0}\<close>,
  \<open>S = {x, y, r, x + n0}\<close>,
  \<open>S = {x + n0, r, y, x}\<close>,
  \<open>S = {xs, nb, rb}\<close>,
  \<open>S = {xs, rb, nb}\<close>,
  \<open>S = {x + y, x + n0, y + r}\<close>,
  \<open>S = {x + y, y + r, x + n0}\<close>,
  \<open>c6ar n0 (y, y) r\<close>,
  \<open>c6ra n0 (y, y) r\<close>]
\<close>

text \<open>The corners of \<^verbatim>\<open>stage3/redesign/DECISION.md\<close> 1.1 in every order, and a variable that
  stands both at a place of an operator and inside an application at another place of it.\<close>

ML_val \<open>
Prototype_Readings.compare_all (Prototype_Readings.first_use_only \<^context>)
  "readings_redesign_mech_4.txt"
 [\<open>c3cg n0 x (c3h x)\<close>,
  \<open>c3cg x (c3h x) n0\<close>,
  \<open>c3cg (c3h x) n0 x\<close>,
  \<open>c3cg n0 x (w + x + r)\<close>,
  \<open>c3cg n0 (w + x + r) x\<close>,
  \<open>c3cg (w + x + r) x n0\<close>,
  \<open>c3cg x (x * n0) r\<close>,
  \<open>c3cg (x * n0) x r\<close>,
  \<open>c3cg r (x * n0) x\<close>,
  \<open>c3cg x (x + n0) r\<close>,
  \<open>x = x * n0 + r\<close>,
  \<open>x * n0 + r = x\<close>,
  \<open>(if bb then x else x * n0) = r\<close>,
  \<open>r = (if bb then x * n0 else x)\<close>,
  \<open>S = {x, x * n0, r}\<close>,
  \<open>S = {r, x * n0, x}\<close>,
  \<open>x \<in> {x * n0 ..< r}\<close>,
  \<open>case_nat r (\<lambda>k. x + n0) m0 = z\<close>,
  \<open>z = case_nat r (\<lambda>k. x + n0) m0\<close>,
  \<open>case_nat (x + n0) (\<lambda>k. r) m0 = z\<close>,
  \<open>case_option r (\<lambda>a. x + n0) oo = z\<close>,
  \<open>(case oo of None \<Rightarrow> r | Some a \<Rightarrow> x + n0) = z\<close>,
  \<open>(if bb then r else x + n0) = z\<close>,
  \<open>z = x * nat \<lfloor>sqrt x\<rfloor>\<close>,
  \<open>z = nat \<lfloor>sqrt x\<rfloor> * x\<close>,
  \<open>x + y \<le> sqrt x\<close>,
  \<open>x \<le> sqrt x + n0\<close>]
\<close>

text \<open>Typed operands on both sides of a parameter; sorts; two applications of which the outer
  one gives the head; further orders of the texts above.\<close>

ML_val \<open>
Prototype_Readings.compare_all (Prototype_Readings.first_use_only \<^context>)
  "readings_redesign_mech_5.txt"
 [\<open>cm2 on_real n0 x\<close>,
  \<open>cm2 on_real x n0\<close>,
  \<open>cm2 on_int r x\<close>,
  \<open>cm2 on_int x r\<close>,
  \<open>y = n0 / 2\<close>,
  \<open>y = 2 / n0\<close>,
  \<open>{x, n0} \<union> {x + m0, r} = S\<close>,
  \<open>{x + m0, r} \<union> {x, n0} = S\<close>,
  \<open>c3cg r x (x * n0)\<close>,
  \<open>c6ar y (n0, y) r\<close>,
  \<open>c6ra y (y, n0) r\<close>,
  \<open>xs = [(if bb then z else x) mod 2, x mod 2 + n0, n0 + i0]\<close>]
\<close>

text \<open>Bound variables and their binder contexts (Rule 2(h), 2(i)).\<close>

ML_val \<open>
Prototype_Readings.compare_all (Prototype_Readings.first_use_only \<^context>)
  "readings_redesign_mech_6.txt"
 [\<open>map (\<lambda>x. sqrt (x - 1)) ns\<close>,
  \<open>map (\<lambda>x. x + r) ns = zs\<close>,
  \<open>zs = map (\<lambda>x. x + r) ns\<close>,
  \<open>(\<forall>x\<in>An. sqrt (x - 1) \<ge> 0) \<and> y = n0\<close>,
  \<open>(\<Sum>x\<in>An. x + r) = z\<close>,
  \<open>z = (\<Sum>x\<in>An. x + 1) + r\<close>,
  \<open>(let y = n0 in y + r) = z\<close>,
  \<open>(let y = n0 + r in sqrt y) = z\<close>,
  \<open>(let y = x in y + n0) = r\<close>,
  \<open>fold (\<lambda>x s. s + x) ns r = z\<close>,
  \<open>fold (\<lambda>x s. s + x) ns z = r\<close>,
  \<open>(\<lambda>x. sqrt (x - 1)) n0 = z\<close>,
  \<open>(case (n0, r) of (a, b) \<Rightarrow> a + b) = z\<close>,
  \<open>(case oo of None \<Rightarrow> x | Some a \<Rightarrow> a + r) = z\<close>,
  \<open>(\<lambda>k. x + k) = (\<lambda>k. r + n0)\<close>,
  \<open>(\<forall>k. x + k = r + n0) \<and> sqrt x = 2\<close>,
  \<open>sum (\<lambda>k. x * k) An = r\<close>,
  \<open>(\<Sum>k\<in>An. x * k) + x = r\<close>]
\<close>

text \<open>A \<open>\<lambda>\<close> at a function position whose result type is fixed: its body's result has that
  type from the start (Rule 2(i)); a fixed position around the body gives its own type instead.\<close>

ML_val \<open>
Prototype_Readings.compare_all (Prototype_Readings.first_use_only \<^context>)
  "readings_redesign_mech_7.txt"
 [\<open>fsum (\<lambda>k. x + n0) = r\<close>,
  \<open>sqrt (x + n0) = r\<close>]
\<close>

end

end
