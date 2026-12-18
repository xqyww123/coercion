theory Coercion_Loss_Census3_Defs
  imports Coercion_Loss_Lib
begin

text \<open>For P4 (D2's narrowed pattern rule), first recorded before it: the definitions that the review
  of the fixes for the losses of census run 3 names for its step 0 (MLML
  \<^verbatim>\<open>stage3/census3/review/REVIEW.md\<close>, section 4, and its concerns shape #2 and shape #6).
  The context has no coercion into \<open>fun\<close>, as the contexts of L001 to L009 have none (concern
  shape #6): an operator whose type is a parameter is an equation at generation.
  \<^item> \<open>c3szw\<close>, \<open>c3szu\<close>, \<open>c3szc\<close>: the probe's copies, by shape, of L001, L006 and L002, whose
    patterns rely on a constructor declared as a coercion;
  \<^item> \<open>c3ev\<close>: the shape of L007 (\<open>Containers/ITP-2013/Clauses.thy\<close>, \<open>eval_bexp\<close>), a pattern
    variable applied to a function of the smaller type;
  \<^item> \<open>c3llh\<close>: the shape of \<open>Mersenne_Primes/Lucas_Lehmer.thy:657\<close> (\<open>lucas_lehmer_hom\<close>);
  \<^item> \<open>c3h\<close>: an untyped constant whose first equation has a narrower right-hand side than its
    second.\<close>

datatype c3ex = C3I nat | C3B bool | C3P c3ex c3ex

declare [[coercion C3I]] [[coercion C3B]]

consts c3n00 :: nat

ML_val \<open>
let
  (*a primrec, read as Loss_Readings.function reads a fun*)
  fun primrec decl srcs =
    Loss_Readings.on_theory (fn lthy =>
      let
        val (_, lthy') =
          BNF_LFP_Rec_Sugar.primrec_cmd {verbose = false} [] [decl]
            (map Loss_Readings.spec srcs) lthy;
      in map Thm.prop_of (Proof_Context.get_thms lthy' (Binding.name_of (#1 decl) ^ ".simps")) end);
in
Prototype_Readings.recorded_once \<^context> "readings_census3_defs.txt" (fn ctxt =>
  (map (Loss_Readings.both ctxt)
   [("fun c3szw (i :: nat) = i | (b :: bool) = 0 | C3P",
     Loss_Readings.function (\<^binding>\<open>c3szw\<close>, SOME "c3ex \<Rightarrow> nat", NoSyn)
      [\<open>c3szw (i :: nat) = i\<close>, \<open>c3szw (b :: bool) = 0\<close>,
       \<open>c3szw (C3P e1 e2) = c3szw e1 + c3szw e2\<close>]),
    ("fun c3szu i = i | C3B | C3P",
     Loss_Readings.function (\<^binding>\<open>c3szu\<close>, SOME "c3ex \<Rightarrow> nat", NoSyn)
      [\<open>c3szu i = i\<close>, \<open>c3szu (C3B b) = 0\<close>, \<open>c3szu (C3P e1 e2) = c3szu e1 + c3szu e2\<close>]),
    ("fun c3szc (no type) C3P | (i :: nat) | (b :: bool)",
     Loss_Readings.function (\<^binding>\<open>c3szc\<close>, NONE, NoSyn)
      [\<open>c3szc (C3P e1 e2) = C3P (c3szc e1) (c3szc e2)\<close>, \<open>c3szc (i :: nat) = i\<close>,
       \<open>c3szc (b :: bool) = b\<close>]),
    ("primrec c3ev :: (nat \<Rightarrow> bool) \<Rightarrow> c3ex \<Rightarrow> bool where c3ev \<Phi> v \<longleftrightarrow> \<Phi> v | C3B | C3P",
     primrec (\<^binding>\<open>c3ev\<close>, SOME "(nat \<Rightarrow> bool) \<Rightarrow> c3ex \<Rightarrow> bool", NoSyn)
      [\<open>c3ev \<Phi> v \<longleftrightarrow> \<Phi> v\<close>, \<open>c3ev \<Phi> (C3B b) \<longleftrightarrow> b\<close>,
       \<open>c3ev \<Phi> (C3P e1 e2) \<longleftrightarrow> c3ev \<Phi> e1 \<and> c3ev \<Phi> e2\<close>]),
    ("definition c3llh :: nat \<Rightarrow> int \<times> int \<Rightarrow> nat \<times> nat where \
      \c3llh m = (\<lambda>(x, y). (nat (x mod m), nat (y mod m)))",
     Loss_Readings.definition
      (\<^binding>\<open>c3llh\<close>, SOME "nat \<Rightarrow> int \<times> int \<Rightarrow> nat \<times> nat", NoSyn)
      \<open>c3llh m = (\<lambda>(x, y). (nat (x mod m), nat (y mod m)))\<close>),
    ("fun c3h (no type) where c3h 0 = c3n00 | c3h (Suc n) = sqrt n",
     Loss_Readings.function (\<^binding>\<open>c3h\<close>, NONE, NoSyn)
      [\<open>c3h 0 = c3n00\<close>, \<open>c3h (Suc n) = sqrt n\<close>])],
   []))
end
\<close>

end
