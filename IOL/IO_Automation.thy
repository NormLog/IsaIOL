theory IO_Automation
  imports "HOL-Library.While_Combinator"
begin

section \<open>Classical semantic interface\<close>

text \<open>A formula denotes the set of worlds in which it holds. Negation is
set complement and disjunction is union. The models of a set of formulas
are the worlds common to all of them. The operation Cn collects every formula
true in all these models, and sat tests whether at least one model exists.\<close>

type_synonym 'w form = "'w set"
type_synonym 'w norms = "('w form \<times> 'w form) set"

definition models :: "'w form set \<Rightarrow> 'w set" where
  "models A = \<Inter>A"
definition Cn :: "'w form set \<Rightarrow> 'w form set" where
  "Cn A = {p. models A \<subseteq> p}"
definition sat :: "'w form set \<Rightarrow> bool" where
  "sat A \<longleftrightarrow> models A \<noteq> {}"
definition imageN :: "'w norms \<Rightarrow> 'w form set \<Rightarrow> 'w form set" where
  "imageN N B = snd ` {n \<in> N. fst n \<in> B}"
definition heads :: "'w norms \<Rightarrow> 'w form set" where
  "heads N = snd ` N"
definition triggered :: "'w norms \<Rightarrow> 'w form set \<Rightarrow> 'w norms" where
  "triggered N A = {n \<in> N. fst n \<in> Cn A}"
definition B1 where "B1 N A = heads (triggered N A)"
definition out1 where "out1 N A = Cn (imageN N (Cn A))"

lemma models_iff [simp]: "w \<in> models A \<longleftrightarrow> (\<forall>p\<in>A. w \<in> p)"
  by (auto simp: models_def)
lemma models_Cn [simp]: "models (Cn A) = models A"
  by (auto simp: models_def Cn_def)
lemma Cn_extensive: "A \<subseteq> Cn A"
  by (auto simp: models_def Cn_def)
lemma Cn_mono: "A \<subseteq> B \<Longrightarrow> Cn A \<subseteq> Cn B"
  by (auto simp: models_def Cn_def)
lemma Cn_idem [simp]: "Cn (Cn A) = Cn A"
  by (auto simp: Cn_def models_def)
lemma models_union: "models (A \<union> B) = models A \<inter> models B"
  by auto
lemma Cn_insert_Cn: "Cn (A \<union> Cn B) = Cn (A \<union> B)"
  by (auto simp: Cn_def models_def)
lemma entailment_SAT: "p \<in> Cn A \<longleftrightarrow> \<not> sat (A \<union> {-p})"
  by (auto simp: models_def Cn_def sat_def)
lemma B1_image: "B1 N A = imageN N (Cn A)"
  by (simp add: B1_def heads_def triggered_def imageN_def)
theorem B1_correct: "Cn (B1 N A) = out1 N A"
  by (simp add: out1_def B1_image)
lemma triggered_mono: "A \<subseteq> B \<Longrightarrow> triggered N A \<subseteq> triggered N B"
  using Cn_mono by (auto simp: triggered_def)
lemma imageN_mono: "B \<subseteq> D \<Longrightarrow> imageN N B \<subseteq> imageN N D"
  by (auto simp: imageN_def)

section \<open>Reusable detachment\<close>

definition step where "step N A S = triggered N (A \<union> heads S)"
definition run3 where
  "run3 N A = while_option (\<lambda>S. step N A S \<noteq> S) (step N A) {}"
definition B3 where "B3 N A = heads (the (run3 N A))"
definition out3 where
  "out3 N A = \<Inter>{Cn (imageN N B) |B.
    A \<subseteq> B \<and> Cn B = B \<and> imageN N B \<subseteq> B}"

lemma step_mono: "mono (step N A)"
  unfolding mono_def step_def heads_def
  by (meson Un_mono image_mono order_refl triggered_mono)
lemma step_bound: "step N A S \<subseteq> N"
  by (auto simp: step_def triggered_def)
theorem run3_terminates: "finite N \<Longrightarrow> \<exists>S. run3 N A = Some S"
  unfolding run3_def
  by (rule while_option_finite_subset_Some[OF step_mono _]) (auto simp: step_def triggered_def)
lemma run3_lfp: "finite N \<Longrightarrow> the (run3 N A) = lfp (step N A)"
  unfolding run3_def
  by (rule lfp_the_while_option[symmetric, OF step_mono _]) (auto simp: step_def triggered_def)

lemma lfp_step_bounded: "lfp (step N A) \<subseteq> N"
  by (rule lfp_lowerbound) (rule step_bound)

lemma lfp_below_closed:
  assumes "A \<subseteq> B" "Cn B = B" "imageN N B \<subseteq> B"
  shows "heads (lfp (step N A)) \<subseteq> imageN N B"
proof -
  let ?T = "{n\<in>N. fst n \<in> B}"
  have h: "heads ?T = imageN N B"
    by (simp add: heads_def imageN_def)
  have "step N A ?T \<subseteq> ?T"
    unfolding step_def triggered_def
    using Cn_mono[of "A \<union> heads ?T" B] assms h by auto
  hence "lfp (step N A) \<subseteq> ?T" by (rule lfp_lowerbound)
  thus ?thesis unfolding h[symmetric] heads_def by blast
qed

lemma lfp_closed_input:
  fixes N :: "'w norms" and A :: "'w form set"
  defines "S \<equiv> lfp (step N A)"
  defines "B \<equiv> Cn (A \<union> heads S)"
  shows "A \<subseteq> B" "Cn B = B" "imageN N B = heads S"
proof -
  show "A \<subseteq> B" unfolding B_def using Cn_extensive by blast
  show "Cn B = B" unfolding B_def by simp
  have "step N A S = S" unfolding S_def by (rule lfp_unfold[OF step_mono, symmetric])
  thus "imageN N B = heads S"
    by (simp add: B_def step_def triggered_def heads_def imageN_def)
qed

theorem B3_correct:
  assumes "finite N"
  shows "Cn (B3 N A) = out3 N A"
proof -
  let ?S = "lfp (step N A)"
  have eq: "B3 N A = heads ?S" by (simp add: B3_def run3_lfp assms)
  have point: "Cn (heads ?S) \<subseteq> Cn (imageN N B)"
    if "A \<subseteq> B" "Cn B = B" "imageN N B \<subseteq> B" for B
    by (rule Cn_mono[OF lfp_below_closed[OF that]])
  have one: "Cn (heads ?S) \<subseteq> out3 N A"
    unfolding out3_def using point by auto
  let ?B = "Cn (A \<union> heads ?S)"
  have cl: "A \<subseteq> ?B" "Cn ?B = ?B" "imageN N ?B = heads ?S"
    using lfp_closed_input[where N=N and A=A] by auto
  have hb: "heads ?S \<subseteq> ?B" using Cn_extensive[of "A \<union> heads ?S"] by blast
  have mem: "Cn (heads ?S) \<in> {Cn (imageN N B) |B.
    A \<subseteq> B \<and> Cn B = B \<and> imageN N B \<subseteq> B}"
    by (rule CollectI, rule exI[of _ ?B]) (simp add: cl hb)
  have two: "out3 N A \<subseteq> Cn (heads ?S)"
    unfolding out3_def by (rule Inter_lower[OF mem])
  show ?thesis unfolding eq by (rule subset_antisym[OF one two])
qed

section \<open>Reasoning by cases\<close>

text \<open>A complete input contains either all formulas true at a particular
world or all formulas. The full theory is the only complete extension of an
inconsistent input, so it must be included among the cases defining out2.\<close>

definition theory_of where "theory_of w = {p. w \<in> p}"
definition complete where "complete V \<longleftrightarrow> V = UNIV \<or> (\<exists>w. V = theory_of w)"
definition out2 where
  "out2 N A = \<Inter>{Cn (imageN N V) |V. A \<subseteq> V \<and> complete V}"
definition weak where
  "weak A S \<longleftrightarrow> S \<noteq> {} \<and> \<Union>(fst ` S) \<in> Cn A"
definition B2 where
  "B2 N A = {\<Union>(snd ` S) |S. S \<subseteq> N \<and> weak A S}"

lemma weak_SAT:
  "weak A S \<longleftrightarrow> S \<noteq> {} \<and> \<not> sat (A \<union> ((\<lambda>n. -fst n) ` S))"
  by (auto simp: weak_def Cn_def sat_def models_def)
lemma B2_sound:
  assumes av: "A \<subseteq> V" and cv: "complete V"
  shows "B2 N A \<subseteq> Cn (imageN N V)"
proof
  fix p assume "p \<in> B2 N A"
  then obtain S where sn: "S \<subseteq> N" and wt: "weak A S"
    and p: "p = \<Union>(snd ` S)" by (auto simp: B2_def)
  show "p \<in> Cn (imageN N V)"
  proof (cases "V = UNIV")
    case True
    obtain n where n: "n \<in> S" using wt unfolding weak_def by blast
    have "snd n \<in> imageN N V" using n sn True by (auto simp: imageN_def)
    thus ?thesis using n p by (auto simp: Cn_def models_def; blast)
  next
    case False
    obtain v where v: "V = theory_of v" using cv False unfolding complete_def by blast
    have va: "v \<in> models A" using av v by (auto simp: theory_of_def)
    have "v \<in> \<Union>(fst ` S)" using wt va unfolding weak_def Cn_def by blast
    then obtain n where n: "n \<in> S" "v \<in> fst n" by blast
    have "snd n \<in> imageN N V"
      using n sn v by (auto simp: imageN_def theory_of_def)
    thus ?thesis using n p by (auto simp: Cn_def models_def; blast)
  qed
qed

lemma B2_models:
  assumes "w \<in> models (B2 N A)"
  shows "w \<in> models (heads N) \<or>
    (\<exists>v\<in>models A. w \<in> models (imageN N (theory_of v)))"
proof (rule ccontr)
  assume neg: "\<not> ?thesis"
  let ?S = "{n\<in>N. w \<notin> snd n}"
  have nh: "w \<notin> models (heads N)" using neg by blast
  obtain n where n: "n \<in> N" "w \<notin> snd n"
    using nh by (auto simp: heads_def)
  have nonempty: "?S \<noteq> {}" using n by blast
  have cover: "\<Union>(fst ` ?S) \<in> Cn A"
  proof (unfold Cn_def, rule CollectI, rule subsetI)
    fix v assume v: "v \<in> models A"
    have "w \<notin> models (imageN N (theory_of v))" using neg v by blast
    then obtain n where "n \<in> N" "v \<in> fst n" "w \<notin> snd n"
      by (auto simp: imageN_def theory_of_def)
    thus "v \<in> \<Union>(fst ` ?S)" by blast
  qed
  have mem: "\<Union>(snd ` ?S) \<in> B2 N A"
    unfolding B2_def
    by (rule CollectI, rule exI[of _ ?S]) (simp only: weak_def nonempty cover; auto)
  have "w \<in> \<Union>(snd ` ?S)" using assms mem by auto
  thus False by auto
qed

lemma out2_member:
  assumes "p \<in> out2 N A" "A \<subseteq> V" "complete V"
  shows "p \<in> Cn (imageN N V)"
proof -
  have mem: "Cn (imageN N V) \<in> {Cn (imageN N W) |W. A \<subseteq> W \<and> complete W}"
    by (rule CollectI, rule exI[of _ V]) (simp add: assms)
  show ?thesis using InterD[OF assms(1)[unfolded out2_def] mem] .
qed

theorem B2_correct: "Cn (B2 N A) = out2 N A"
proof (rule subset_antisym)
  have point: "Cn (B2 N A) \<subseteq> Cn (imageN N V)"
    if "A \<subseteq> V" "complete V" for V
    using Cn_mono[OF B2_sound[OF that]] by simp
  show "Cn (B2 N A) \<subseteq> out2 N A"
    unfolding out2_def using point by auto
  show "out2 N A \<subseteq> Cn (B2 N A)"
  proof
    fix p assume p: "p \<in> out2 N A"
    have all: "p \<in> Cn (heads N)"
      using out2_member[OF p, where V=UNIV]
      by (simp add: complete_def imageN_def heads_def)
    have each: "v \<in> models A \<Longrightarrow> p \<in> Cn (imageN N (theory_of v))" for v
    proof -
      assume "v \<in> models A"
      hence av: "A \<subseteq> theory_of v" by (auto simp: theory_of_def)
      show "p \<in> Cn (imageN N (theory_of v))"
        by (rule out2_member[OF p av]) (unfold complete_def; blast)
    qed
    show "p \<in> Cn (B2 N A)"
    proof (unfold Cn_def, rule CollectI, rule subsetI)
      fix w assume wm: "w \<in> models (B2 N A)"
      show "w \<in> p" using B2_models[OF wm] all each
        unfolding Cn_def by blast
    qed
  qed
qed

lemma finite_B1: "finite N \<Longrightarrow> finite (B1 N A)"
  unfolding B1_def heads_def triggered_def by simp
lemma finite_B2: "finite N \<Longrightarrow> finite (B2 N A)"
proof -
  assume "finite N"
  have "B2 N A \<subseteq> (\<lambda>S. \<Union>(snd ` S)) ` Pow N"
    by (auto simp: B2_def)
  thus ?thesis using \<open>finite N\<close> finite_subset by blast
qed
lemma finite_B3: "finite N \<Longrightarrow> finite (B3 N A)"
proof -
  assume f: "finite N"
  have "finite (lfp (step N A))"
    using finite_subset[OF lfp_step_bounded f] .
  thus ?thesis by (simp add: B3_def run3_lfp f heads_def)
qed

section \<open>Basic reusable output\<close>

definition material where "material N = (\<lambda>n. -fst n \<union> snd n) ` N"
definition out4 where
  "out4 N A = \<Inter>{Cn (imageN N V) |V.
    A \<subseteq> V \<and> complete V \<and> imageN N V \<subseteq> V}"
definition B4 where "B4 N A = B2 N (A \<union> material N)"

lemma material_complete:
  assumes "complete V"
  shows "material N \<subseteq> V \<longleftrightarrow> imageN N V \<subseteq> V"
proof (cases "V = UNIV")
  case True
  thus ?thesis by simp
next
  case False
  obtain v where v: "V = theory_of v" using assms False unfolding complete_def by blast
  have left: "material N \<subseteq> V \<longleftrightarrow> (\<forall>n\<in>N. v \<in> fst n \<longrightarrow> v \<in> snd n)"
    by (auto simp: v material_def theory_of_def)
  have right: "imageN N V \<subseteq> V \<longleftrightarrow> (\<forall>n\<in>N. v \<in> fst n \<longrightarrow> v \<in> snd n)"
    by (auto simp: v imageN_def theory_of_def)
  show ?thesis by (simp only: left right)
qed
lemma out4_reduction: "out4 N A = out2 N (A \<union> material N)"
proof -
  have cond: "(A \<subseteq> V \<and> complete V \<and> imageN N V \<subseteq> V) =
    (A \<union> material N \<subseteq> V \<and> complete V)" for V
    using material_complete[where V=V and N=N] by auto
  show ?thesis unfolding out4_def out2_def cond by simp
qed
theorem B4_correct: "Cn (B4 N A) = out4 N A"
  by (simp add: B4_def B2_correct out4_reduction)
lemma finite_B4: "finite N \<Longrightarrow> finite (B4 N A)"
  by (simp add: B4_def finite_B2)

section \<open>Throughput and identity norms\<close>

definition identity_norms :: "'w norms" where
  "identity_norms = {(p,p) |p. True}"

lemma imageN_union: "imageN (N \<union> M) B = imageN N B \<union> imageN M B"
proof -
  have eq: "{n \<in> N \<union> M. fst n \<in> B} =
    {n \<in> N. fst n \<in> B} \<union> {n \<in> M. fst n \<in> B}" by blast
  show ?thesis by (simp only: imageN_def eq image_Un)
qed
lemma imageN_identity [simp]: "imageN identity_norms B = B"
proof (rule subset_antisym)
  show "imageN identity_norms B \<subseteq> B"
    by (auto simp: imageN_def identity_norms_def)
  show "B \<subseteq> imageN identity_norms B"
  proof
    fix p assume pb: "p \<in> B"
    have ip: "(p,p) \<in> identity_norms"
      unfolding identity_norms_def by (rule CollectI, rule exI[of _ p]) simp
    have mem: "(p,p) \<in> {n\<in>identity_norms. fst n \<in> B}" using ip pb by simp
    have "snd (p,p) \<in> snd ` {n\<in>identity_norms. fst n \<in> B}" by (rule imageI[OF mem])
    thus "p \<in> imageN identity_norms B" by (simp add: imageN_def)
  qed
qed
lemma Cn_UNIV [simp]: "Cn UNIV = UNIV"
  by (auto simp: Cn_def models_def)
lemma models_theory [simp]: "models (theory_of v) = {v}"
proof -
  have mem: "{v} \<in> theory_of v" by (simp add: theory_of_def)
  have upper: "models (theory_of v) \<subseteq> {v}" using mem by auto
  have lower: "v \<in> models (theory_of v)" by (simp add: theory_of_def)
  show ?thesis using upper lower by blast
qed
lemma Cn_theory [simp]: "Cn (theory_of v) = theory_of v"
  by (simp only: Cn_def models_theory; auto simp: theory_of_def)
lemma Cn_theory_union:
  "Cn (theory_of v \<union> D) = (if D \<subseteq> theory_of v then theory_of v else UNIV)"
proof -
  have mm: "models (theory_of v \<union> D) =
    (if D \<subseteq> theory_of v then {v} else {})"
    by (simp only: models_union models_theory; auto simp: theory_of_def)
  show ?thesis by (simp only: Cn_def mm; auto simp: theory_of_def)
qed
lemma Cn_union_theory:
  "Cn (D \<union> theory_of v) = (if D \<subseteq> theory_of v then theory_of v else UNIV)"
  by (subst Un_commute) (rule Cn_theory_union)
lemma complete_Cn: "complete V \<Longrightarrow> Cn V = V"
  by (auto simp: complete_def)
lemma complete_extensions:
  "\<Inter>{V. A \<subseteq> V \<and> complete V} = Cn A"
proof (rule subset_antisym)
  show "\<Inter>{V. A \<subseteq> V \<and> complete V} \<subseteq> Cn A"
  proof
    fix p assume p: "p \<in> \<Inter>{V. A \<subseteq> V \<and> complete V}"
    show "p \<in> Cn A"
    proof (unfold Cn_def, rule CollectI, rule subsetI)
      fix v assume v: "v \<in> models A"
      have av: "A \<subseteq> theory_of v" using v by (auto simp: theory_of_def)
      have cv: "complete (theory_of v)" unfolding complete_def by blast
      have mem: "theory_of v \<in> {V. A \<subseteq> V \<and> complete V}" using av cv by simp
      have "p \<in> theory_of v" using InterD[OF p mem] .
      thus "v \<in> p" by (simp add: theory_of_def)
    qed
  qed
next
  have point: "Cn A \<subseteq> V" if "A \<subseteq> V" "complete V" for V
    using Cn_mono[OF that(1)] complete_Cn[OF that(2)] by simp
  show "Cn A \<subseteq> \<Inter>{V. A \<subseteq> V \<and> complete V}" using point by auto
qed

lemma Cn_Cn_union: "Cn (Cn A \<union> B) = Cn (A \<union> B)"
proof -
  have "Cn (Cn A \<union> B) = Cn (B \<union> Cn A)" by (simp only: Un_commute)
  also have "... = Cn (B \<union> A)" by (rule Cn_insert_Cn)
  also have "... = Cn (A \<union> B)" by (simp only: Un_commute)
  finally show ?thesis .
qed

theorem throughput1_correct:
  "Cn (A \<union> B1 N A) = out1 (N \<union> identity_norms) A"
  by (simp add: out1_def imageN_union B1_image Un_commute Cn_insert_Cn Cn_Cn_union)

lemma out2_iff:
  "p \<in> out2 N A \<longleftrightarrow> (\<forall>V. A \<subseteq> V \<longrightarrow> complete V \<longrightarrow> p \<in> Cn (imageN N V))"
proof
  assume p: "p \<in> out2 N A"
  show "\<forall>V. A \<subseteq> V \<longrightarrow> complete V \<longrightarrow> p \<in> Cn (imageN N V)"
    using out2_member[OF p] by blast
next
  assume "\<forall>V. A \<subseteq> V \<longrightarrow> complete V \<longrightarrow> p \<in> Cn (imageN N V)"
  thus "p \<in> out2 N A" unfolding out2_def by auto
qed

lemma throughput2_reduction:
  "out2 (N \<union> identity_norms) A = Cn (A \<union> material N)"
proof -
  have eq: "Cn (imageN (N \<union> identity_norms) V) =
    (if material N \<subseteq> V then V else UNIV)" if "complete V" for V
    using that material_complete[OF that, of N]
    by (auto simp: complete_def imageN_union Cn_theory_union Cn_union_theory)
  have "out2 (N \<union> identity_norms) A =
    \<Inter>{V. A \<union> material N \<subseteq> V \<and> complete V}"
    by (rule set_eqI) (auto simp: out2_iff eq)
  thus ?thesis using complete_extensions[of "A \<union> material N"] by simp
qed

lemma out4_iff:
  "p \<in> out4 N A \<longleftrightarrow> (\<forall>V. A \<subseteq> V \<longrightarrow> complete V \<longrightarrow>
    imageN N V \<subseteq> V \<longrightarrow> p \<in> Cn (imageN N V))"
proof
  assume p: "p \<in> out4 N A"
  show "\<forall>V. A \<subseteq> V \<longrightarrow> complete V \<longrightarrow> imageN N V \<subseteq> V \<longrightarrow>
    p \<in> Cn (imageN N V)"
  proof (intro allI impI)
    fix V assume av: "A \<subseteq> V" and cv: "complete V" and nv: "imageN N V \<subseteq> V"
    have mem: "Cn (imageN N V) \<in> {Cn (imageN N W) |W.
      A \<subseteq> W \<and> complete W \<and> imageN N W \<subseteq> W}"
      by (rule CollectI, rule exI[of _ V]) (simp add: av cv nv)
    show "p \<in> Cn (imageN N V)" using InterD[OF p[unfolded out4_def] mem] .
  qed
next
  assume "\<forall>V. A \<subseteq> V \<longrightarrow> complete V \<longrightarrow> imageN N V \<subseteq> V \<longrightarrow>
    p \<in> Cn (imageN N V)"
  thus "p \<in> out4 N A" unfolding out4_def by auto
qed

lemma throughput4_reduction:
  "out4 (N \<union> identity_norms) A = Cn (A \<union> material N)"
proof -
  have eq: "Cn (imageN (N \<union> identity_norms) V) = V"
    if "complete V" "imageN N V \<subseteq> V" for V
    using that complete_Cn[OF that(1)]
    by (simp add: imageN_union Un_absorb1)
  have cond: "(A \<subseteq> V \<and> complete V \<and> imageN (N \<union> identity_norms) V \<subseteq> V) =
    (A \<union> material N \<subseteq> V \<and> complete V)" for V
    using material_complete[where N=N and V=V] by (auto simp: imageN_union)
  have val: "Cn (imageN (N \<union> identity_norms) V) = V"
    if "A \<subseteq> V \<and> complete V \<and> imageN (N \<union> identity_norms) V \<subseteq> V" for V
    by (rule eq) (use that in \<open>auto simp: imageN_union\<close>)
  have sets: "{Cn (imageN (N \<union> identity_norms) V) |V.
    A \<subseteq> V \<and> complete V \<and> imageN (N \<union> identity_norms) V \<subseteq> V} =
    {V. A \<union> material N \<subseteq> V \<and> complete V}"
  proof (rule set_eqI, rule iffI)
    fix X assume "X \<in> {Cn (imageN (N \<union> identity_norms) V) |V.
      A \<subseteq> V \<and> complete V \<and> imageN (N \<union> identity_norms) V \<subseteq> V}"
    then obtain V where xv: "X = Cn (imageN (N \<union> identity_norms) V)"
      and c: "A \<subseteq> V \<and> complete V \<and> imageN (N \<union> identity_norms) V \<subseteq> V" by blast
    have "X = V" using xv val[OF c] by simp
    thus "X \<in> {V. A \<union> material N \<subseteq> V \<and> complete V}"
      using c cond[of V] by simp
  next
    fix X assume x: "X \<in> {V. A \<union> material N \<subseteq> V \<and> complete V}"
    have c: "A \<subseteq> X \<and> complete X \<and> imageN (N \<union> identity_norms) X \<subseteq> X"
      using x cond[of X] by simp
    show "X \<in> {Cn (imageN (N \<union> identity_norms) V) |V.
      A \<subseteq> V \<and> complete V \<and> imageN (N \<union> identity_norms) V \<subseteq> V}"
      by (rule CollectI, rule exI[of _ X]) (simp add: c val[OF c])
  qed
  show ?thesis unfolding out4_def sets by (rule complete_extensions)
qed

lemma throughput3_reduction:
  assumes f: "finite N"
  shows "out3 (N \<union> identity_norms) A = Cn (A \<union> B3 N A)"
proof -
  let ?S = "lfp (step N A)"
  let ?B = "Cn (A \<union> heads ?S)"
  have basis: "B3 N A = heads ?S" by (simp add: B3_def run3_lfp f)
  have closed: "A \<subseteq> ?B" "Cn ?B = ?B" "imageN N ?B = heads ?S"
    using lfp_closed_input[where N=N and A=A] by auto
  have ib: "imageN N ?B \<subseteq> ?B" using closed Cn_extensive by blast
  have eq: "Cn (imageN (N \<union> identity_norms) B) = B"
    if "Cn B = B" "imageN N B \<subseteq> B" for B
    using that by (simp add: imageN_union Un_absorb1)
  have point: "?B \<subseteq> B" if "A \<subseteq> B" "Cn B = B" "imageN N B \<subseteq> B" for B
  proof -
    have "heads ?S \<subseteq> imageN N B" by (rule lfp_below_closed[OF that])
    hence "A \<union> heads ?S \<subseteq> B" using that by blast
    thus ?thesis using Cn_mono[of "A \<union> heads ?S" B] that(2) by simp
  qed
  have lower: "?B \<subseteq> out3 (N \<union> identity_norms) A"
  proof
    fix p assume pb: "p \<in> ?B"
    show "p \<in> out3 (N \<union> identity_norms) A"
    unfolding out3_def
    proof (rule InterI)
      fix X assume "X \<in> {Cn (imageN (N \<union> identity_norms) B) |B.
        A \<subseteq> B \<and> Cn B = B \<and> imageN (N \<union> identity_norms) B \<subseteq> B}"
      then obtain B where x: "X = Cn (imageN (N \<union> identity_norms) B)"
        and ab: "A \<subseteq> B" and cb: "Cn B = B"
        and nb: "imageN (N \<union> identity_norms) B \<subseteq> B" by blast
      have n: "imageN N B \<subseteq> B" using nb by (simp add: imageN_union)
      have xb: "X = B" using x eq[OF cb n] by simp
      have "?B \<subseteq> B" by (rule point[OF ab cb n])
      thus "p \<in> X" using pb xb by auto
    qed
  qed
  have ip: "imageN (N \<union> identity_norms) ?B \<subseteq> ?B"
    using ib by (simp add: imageN_union)
  have vb: "Cn (imageN (N \<union> identity_norms) ?B) = ?B" by (rule eq[OF closed(2) ib])
  have mem: "?B \<in> {Cn (imageN (N \<union> identity_norms) B) |B.
    A \<subseteq> B \<and> Cn B = B \<and> imageN (N \<union> identity_norms) B \<subseteq> B}"
    by (rule CollectI, rule exI[of _ ?B]) (simp add: vb closed(1,2) ip)
  have upper: "out3 (N \<union> identity_norms) A \<subseteq> ?B"
    unfolding out3_def by (rule Inter_lower[OF mem])
  show ?thesis unfolding basis by (rule subset_antisym[OF upper lower])
qed

lemma finite_throughput_bases:
  assumes "finite N" "finite A"
  shows "finite (A \<union> B1 N A)" "finite (A \<union> B3 N A)"
    "finite (A \<union> material N)"
  using assms finite_B1 finite_B3 by (auto simp: material_def)

end
