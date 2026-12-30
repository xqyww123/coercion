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

text \<open>A conflict outside P7's conditions (13.5 T9; review 3 of round 3, 3.3): \<open>tc9\<close> and \<open>te9\<close>
  have the lower bound \<open>tr9\<close> in common, nothing above either, and only \<open>te9\<close> is an instance of
  \<open>cls\<close>; the only reading of \<open>fc9 x \<and> fe9 y \<and> x = (y :: _::cls)\<close> has \<open>x :: tr9\<close>, \<open>y :: te9\<close>.\<close>

class cls

typedecl tr9
typedecl tc9
typedecl te9

instance te9 :: cls ..

consts
  tr2c9 :: "tr9 \<Rightarrow> tc9"
  tr2e9 :: "tr9 \<Rightarrow> te9"
  fc9 :: "tc9 \<Rightarrow> bool"
  fe9 :: "te9 \<Rightarrow> bool"

declare [[coercion tr2c9]] [[coercion tr2e9]]

context
  fixes p :: point and c :: small and b :: bool and Gb :: "big group"
begin

ML_val \<open>
Prototype_Readings.compare_errors \<^context> "readings_errors_3.txt"
 [\<open>gq y \<and> cg (p::point) ((\<in>) y)\<close>,
  \<open>c3in_r a I \<and> c3in_i a I\<close>,
  \<open>c3tr A = (1::real) \<and> c3on_cbox A\<close>,
  \<open>on_other (id (if b then w else c))\<close>,
  \<open>on_other (id (pick H w)) \<and> H = Gb\<close>,
  \<open>fc9 x \<and> fe9 y \<and> x = (y :: _::cls)\<close>]
\<close>

end


section \<open>Small random tests (13.5 T12)\<close>

text \<open>For each of 30 coercion graphs over the types \<open>rt0\<close> to \<open>rt4\<close> (each coercion \<open>rcij\<close> from
  \<open>rti\<close> to \<open>rtj\<close>, \<open>i < j\<close>, is in the graph or not), 8 texts, conjunctions of two to four atoms, are
  read under every setting of the solver.  Each ends in a reading or an error, with no other
  exception, and all settings give the same result; there are texts of both kinds.  A fixed linear
  congruential generator chooses the graphs and the texts, so each run reads the same.  The texts
  are read from strings, without positions.\<close>

typedecl rt0
typedecl rt1
typedecl rt2
typedecl rt3
typedecl rt4

consts
  rc01 :: "rt0 \<Rightarrow> rt1"
  rc02 :: "rt0 \<Rightarrow> rt2"
  rc03 :: "rt0 \<Rightarrow> rt3"
  rc04 :: "rt0 \<Rightarrow> rt4"
  rc12 :: "rt1 \<Rightarrow> rt2"
  rc13 :: "rt1 \<Rightarrow> rt3"
  rc14 :: "rt1 \<Rightarrow> rt4"
  rc23 :: "rt2 \<Rightarrow> rt3"
  rc24 :: "rt2 \<Rightarrow> rt4"
  rc34 :: "rt3 \<Rightarrow> rt4"
  rp0 :: "rt0 \<Rightarrow> bool"
  rp1 :: "rt1 \<Rightarrow> bool"
  rp2 :: "rt2 \<Rightarrow> bool"
  rp3 :: "rt3 \<Rightarrow> bool"
  rp4 :: "rt4 \<Rightarrow> bool"
  ra0 :: rt0
  ra1 :: rt1
  ra2 :: rt2
  ra3 :: rt3
  ra4 :: rt4

ML_val \<open>
local

val n = 5;
val edges = maps (fn i => map (pair i) (i + 1 upto n - 1)) (0 upto n - 1);

(*a number below k, and the next state*)
fun pick k s =
  let val s' = (s * 1103515245 + 12345) mod 2147483648
  in ((s' div 65536) mod k, s') end;

fun graph ctxt s =
  fold (fn (i, j) => fn (ctxt', s) =>
      let
        val (b, s') = pick 2 s;
        val c = "rc" ^ string_of_int i ^ string_of_int j;
        val coercion = Proof_Context.read_const {proper = true, strict = true} ctxt' c;
      in (if b = 1 then Context.proof_map (Subtyping.add_coercion coercion) ctxt' else ctxt', s')
      end)
    edges (ctxt, s);

val vars = ["x", "y", "z"];

fun atom s =
  let
    val (k, s1) = pick 5 s;
    val (i, s2) = pick n s1;
    val (v, s3) = pick 3 s2;
    val (w, s4) = pick 3 s3;
    val (x, y, a) = (nth vars v, nth vars w, string_of_int i);
    val text =
      (case k of
        0 => "rp" ^ a ^ " " ^ x
      | 1 => x ^ " = " ^ y
      | 2 => x ^ " = ra" ^ a
      | 3 => "rp" ^ a ^ " (if b then " ^ x ^ " else " ^ y ^ ")"
      | _ => "{" ^ x ^ ", " ^ y ^ "} = {ra" ^ a ^ "}");
  in (text, s4) end;

fun text s =
  let val (m, s1) = pick 3 s
  in fold_map (K atom) (1 upto m + 2) s1 |>> space_implode " \<and> " end;

fun read ctxt (name, put) t =
  let val ctxt' = ctxt |> Config.put Coercion_Inference.coercion_legacy false |> put
  in (name, Exn.result (Syntax.read_term ctxt') t) end;

fun case_of ctxt t (failures, (reads, errors)) =
  let
    val results = map (fn setting => read ctxt setting t) Prototype_Readings.settings;
    val (_, first) = hd results;
    val raised =
      results |> map_filter (fn (name, Exn.Exn exn) =>
          (case exn of
            ERROR _ => NONE
          | _ => SOME (quote t ^ " raises under " ^ name ^ ": " ^ Runtime.exn_message exn))
        | _ => NONE);
    val differ =
      results |> map_filter (fn (name, r) =>
        if Prototype_Readings.same_result ctxt (first, r) then NONE
        else SOME (quote t ^ " reads differently under " ^ name));
    val counts = (case first of Exn.Res _ => (reads + 1, errors) | _ => (reads, errors + 1));
  in (failures @ raised @ differ, counts) end;

fun run 0 _ _ acc = acc
  | run g ctxt s acc =
      let
        val (ctxt', s1) = graph ctxt s;
        val (texts, s2) = fold_map (K text) (1 upto 8) s1;
      in run (g - 1) ctxt s2 (fold (case_of ctxt') texts acc) end;

in

val _ =
  let val (failures, (reads, errors)) = run 30 \<^context> 1 ([], (0, 0)) in
    Prototype_Readings.conclude
      (failures @
        (if reads = 0 then ["no random text reads"] else []) @
        (if errors = 0 then ["no random text ends in an error"] else []))
  end;

end
\<close>

end
