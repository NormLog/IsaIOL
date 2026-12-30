theory IO_MUS
  imports IO_Reference_Engine IO_Preferred
begin

section \<open>Tagged SAT clauses and minimal unsatisfiability\<close>

text \<open>To test whether a nonempty norm set is weakly triggered, combine the
input formulas with the negations of the norm bodies. The combination is
unsatisfiable exactly when the input entails the disjunction of the bodies.
InputClause records an input formula. NormClause records the whole norm,
although only its negated body enters the test. The tags distinguish inputs
from norm contributions and preserve norms with equal bodies but different
heads.

Suppose the input and norm set are finite and the input is consistent.
Each minimal unsatisfiable subset (MUS) of the tagged items determines a
weakly triggered set of norms via its norm tags.
Such a set need not be minimal, but every weakly triggered set contains one
of these projections. The corresponding disjunctions of heads therefore
generate the same theory as the full basis B2. With inconsistent input,
a MUS may contain only input formulas. Every singleton norm set is then
weakly triggered, so the set of all norm heads suffices as a basis.\<close>

datatype 'a mus_item = InputClause "'a pformula"
  | NormClause "'a pformula \<times> 'a pformula"
fun item_formula where
  "item_formula (InputClause p) = p"
| "item_formula (NormClause n) = Neg (fst n)"
definition item_sat where
  "item_sat C = satisfiable (item_formula ` C)"
definition is_mus where
  "is_mus C \<longleftrightarrow> \<not> item_sat C \<and> (\<forall>T. T \<subset> C \<longrightarrow> item_sat T)"
definition query_set where
  "query_set A N = InputClause ` A \<union> NormClause ` N"
definition norm_support where
  "norm_support C = {n. NormClause n \<in> C}"

lemma item_sat_mono:
  "X \<subseteq> Y \<Longrightarrow> item_sat Y \<Longrightarrow> item_sat X"
  by (auto simp: item_sat_def satisfiable_def)
lemma item_sat_query:
  "item_sat (query_set A N) \<longleftrightarrow>
    (\<exists>v. (\<forall>p\<in>A. holds v p) \<and> (\<forall>n\<in>N. \<not> holds v (fst n)))"
  by (simp add: item_sat_def query_set_def satisfiable_def ball_Un)
lemma item_sat_inputs [simp]: "item_sat (query_set A {}) = satisfiable A"
  by (simp add: item_sat_query satisfiable_def)
lemma weak_query_connection:
  "weak (translate A) (translate_norms N) \<longleftrightarrow>
    N \<noteq> {} \<and> \<not> item_sat (query_set A N)"
  by (auto simp: weak_def Cn_def models_translate translate_norms_image
      item_sat_query denote_def image_image)

lemma mus_single_deletion:
  "is_mus C \<longleftrightarrow> \<not> item_sat C \<and> (\<forall>c\<in>C. item_sat (C - {c}))"
proof
  assume "is_mus C"
  thus "\<not> item_sat C \<and> (\<forall>c\<in>C. item_sat (C - {c}))"
    by (auto simp: is_mus_def)
next
  assume a: "\<not> item_sat C \<and> (\<forall>c\<in>C. item_sat (C - {c}))"
  have "item_sat T" if sub: "T \<subset> C" for T
  proof -
    obtain c where c: "c \<in> C" "c \<notin> T" using sub by blast
    have "T \<subseteq> C - {c}" using sub c by blast
    thus ?thesis by (rule item_sat_mono) (use a c in blast)
  qed
  thus "is_mus C" using a by (simp add: is_mus_def)
qed

lemma finite_unsat_has_mus:
  assumes "finite D" "\<not> item_sat D"
  shows "\<exists>C. C \<subseteq> D \<and> is_mus C"
proof -
  let ?F = "{C\<in>Pow D. \<not> item_sat C}"
  have f: "finite ?F" using assms by simp
  have ne: "?F \<noteq> {}" using assms by blast
  obtain C where c: "C \<in> ?F" "\<forall>T\<in>?F. T \<subseteq> C \<longrightarrow> C = T"
    using finite_has_minimal[OF f ne] by blast
  have "is_mus C" using c unfolding is_mus_def by blast
  thus ?thesis using c by blast
qed

section \<open>A concrete MUS enumerator and its backend contract\<close>

definition exec_mus_test :: "'a mus_item list \<Rightarrow> bool" where
  "exec_mus_test C = (\<not> prop_sat (map item_formula C) \<and>
    list_all (\<lambda>c. prop_sat (map item_formula (filter (\<lambda>d. d \<noteq> c) C))) C)"
lemma exec_mus_test_correct: "exec_mus_test C = is_mus (set C)"
  by (simp add: exec_mus_test_def prop_sat_correct mus_single_deletion
      item_sat_def list_all_iff set_diff_eq)

definition exec_muses where
  "exec_muses D = filter exec_mus_test (sublists D)"
lemma image_restrict:
  "f ` {x\<in>A. P (f x)} = {y\<in>f ` A. P y}"
  by (auto simp: image_iff)
theorem mus_formula_image:
  assumes m: "is_mus C"
  shows "\<not> satisfiable (item_formula ` C)"
    "\<And>G. G \<subset> item_formula ` C \<Longrightarrow> satisfiable G"
proof -
  show "\<not> satisfiable (item_formula ` C)"
    using m by (simp add: is_mus_def item_sat_def)
  fix G assume g: "G \<subset> item_formula ` C"
  let ?T = "{c\<in>C. item_formula c \<in> G}"
  have im: "item_formula ` ?T = G"
    using g by (auto simp: image_restrict)
  have sub: "?T \<subseteq> C" by auto
  have ne: "?T \<noteq> C" using g im by blast
  have "?T \<subset> C" using sub ne by blast
  hence "item_sat ?T" using m by (simp add: is_mus_def)
  thus "satisfiable G" by (simp only: item_sat_def im)
qed

lemma image_filter_list:
  "f ` set (filter (\<lambda>x. P (f x)) xs) = {y\<in>f ` set xs. P y}"
  by (auto simp: image_iff)

theorem exec_muses_correct:
  "set ` set (exec_muses D) = {C. C \<subseteq> set D \<and> is_mus C}"
  by (simp add: exec_muses_def exec_mus_test_correct[abs_def] image_restrict sublists_sets)

definition mus_enumerator_correct where
  "mus_enumerator_correct enumerate \<longleftrightarrow>
    (\<forall>D. set ` set (enumerate D) = {C. C \<subseteq> set D \<and> is_mus C})"
lemma concrete_mus_enumerator: "mus_enumerator_correct exec_muses"
  by (simp add: mus_enumerator_correct_def exec_muses_correct)

section \<open>Projection of MUSes to weakly triggered norm sets\<close>

lemma support_subset:
  "C \<subseteq> query_set A N \<Longrightarrow> norm_support C \<subseteq> N"
  by (auto simp: norm_support_def query_set_def)
lemma support_query_cover:
  "C \<subseteq> query_set A N \<Longrightarrow> C \<subseteq> query_set A (norm_support C)"
  by (auto simp: query_set_def norm_support_def split: mus_item.splits)
lemma translate_norms_mono:
  "M \<subseteq> N \<Longrightarrow> translate_norms M \<subseteq> translate_norms N"
  by (simp add: translate_norms_image image_mono)

lemma unsat_support_weak:
  assumes cs: "C \<subseteq> query_set A N" and u: "\<not> item_sat C" and a: "satisfiable A"
  shows "weak (translate A) (translate_norms (norm_support C))"
proof -
  have cover: "C \<subseteq> query_set A (norm_support C)" by (rule support_query_cover[OF cs])
  have unsat: "\<not> item_sat (query_set A (norm_support C))"
    using item_sat_mono[OF cover] u by blast
  have nonempty: "norm_support C \<noteq> {}" using unsat a by auto
  show ?thesis using unsat nonempty by (simp add: weak_query_connection)
qed

definition mus_supports where
  "mus_supports A N = (\<lambda>C. translate_norms (norm_support C)) `
    {C. C \<subseteq> query_set A N \<and> is_mus C}"
lemma mus_supports_sound:
  assumes "satisfiable A" "S \<in> mus_supports A N"
  shows "S \<subseteq> translate_norms N \<and> weak (translate A) S"
proof -
  obtain C where c: "C \<subseteq> query_set A N" "is_mus C"
    "S = translate_norms (norm_support C)"
    using assms(2) by (auto simp: mus_supports_def)
  have sub: "S \<subseteq> translate_norms N"
    unfolding c(3) by (rule translate_norms_mono[OF support_subset[OF c(1)]])
  have u: "\<not> item_sat C" using c(2) by (simp add: is_mus_def)
  have w: "weak (translate A) S"
    unfolding c(3) by (rule unsat_support_weak[OF c(1) u assms(1)])
  show ?thesis using sub w by simp
qed

lemma mus_supports_cover:
  assumes fa: "finite A" and fn: "finite N" and a: "satisfiable A"
    and sn: "S \<subseteq> translate_norms N" and w: "weak (translate A) S"
  shows "\<exists>T\<in>mus_supports A N. T \<subseteq> S"
proof -
  have pow: "translate_norms ` Pow N = Pow (translate_norms N)"
    unfolding translate_norms_image[abs_def] by (rule image_Pow_surj) simp
  have "S \<in> translate_norms ` Pow N" using sn by (simp only: pow Pow_iff)
  then obtain M where m: "M \<subseteq> N" "translate_norms M = S" by auto
  have fm: "finite M" by (rule finite_subset[OF m(1) fn])
  have fq: "finite (query_set A M)" by (simp add: query_set_def fa fm)
  have uq: "\<not> item_sat (query_set A M)"
    using w unfolding m(2)[symmetric] weak_query_connection by blast
  obtain C where c: "C \<subseteq> query_set A M" "is_mus C"
    using finite_unsat_has_mus[OF fq uq] by blast
  have qmono: "query_set A M \<subseteq> query_set A N"
    unfolding query_set_def by (rule Un_mono[OF subset_refl image_mono[OF m(1)]])
  have cn: "C \<subseteq> query_set A N" by (rule subset_trans[OF c(1) qmono])
  have mem: "translate_norms (norm_support C) \<in> mus_supports A N"
    unfolding mus_supports_def by (rule imageI) (simp add: cn c(2))
  have sub: "translate_norms (norm_support C) \<subseteq> S"
    unfolding m(2)[symmetric] by (rule translate_norms_mono[OF support_subset[OF c(1)]])
  show ?thesis using mem sub by blast
qed

theorem minimal_weak_MUS_complete:
  assumes fa: "finite A" and fn: "finite N" and a: "satisfiable A"
    and sn: "S \<subseteq> translate_norms N" and w: "weak (translate A) S"
    and minimal: "\<And>T. T \<subset> S \<Longrightarrow> \<not> weak (translate A) T"
  shows "S \<in> mus_supports A N"
proof -
  obtain T where t: "T \<in> mus_supports A N" "T \<subseteq> S"
    using mus_supports_cover[OF fa fn a sn w] by blast
  have wt: "weak (translate A) T" using mus_supports_sound[OF a t(1)] by simp
  have "T = S" using minimal t(2) wt by blast
  thus ?thesis using t(1) by simp
qed

section \<open>Basis correctness from soundness and coverage\<close>

definition weak_family_basis where
  "weak_family_basis F = (\<lambda>S. \<Union>(snd ` S)) ` F"
lemma weak_family_basis_correct:
  assumes sound: "\<And>S. S \<in> F \<Longrightarrow> S \<subseteq> N \<and> weak A S"
    and cover: "\<And>S. S \<subseteq> N \<Longrightarrow> weak A S \<Longrightarrow> \<exists>T\<in>F. T \<subseteq> S"
  shows "Cn (weak_family_basis F) = Cn (B2 N A)"
proof (rule subset_antisym)
  have "weak_family_basis F \<subseteq> B2 N A"
    using sound by (auto simp: weak_family_basis_def B2_def)
  thus "Cn (weak_family_basis F) \<subseteq> Cn (B2 N A)" by (rule Cn_mono)
next
  have "B2 N A \<subseteq> Cn (weak_family_basis F)"
  proof
    fix p assume "p \<in> B2 N A"
    then obtain S where s: "S \<subseteq> N" "weak A S" "p = \<Union>(snd ` S)"
      by (auto simp: B2_def)
    obtain T where t: "T \<in> F" "T \<subseteq> S" using cover[OF s(1,2)] by blast
    have mem: "\<Union>(snd ` T) \<in> weak_family_basis F"
      unfolding weak_family_basis_def using t(1) by blast
    have lower: "models (weak_family_basis F) \<subseteq> \<Union>(snd ` T)"
      unfolding models_def by (rule Inter_lower[OF mem])
    have sub: "\<Union>(snd ` T) \<subseteq> p" unfolding s(3)
      by (rule Union_mono[OF image_mono[OF t(2)]])
    show "p \<in> Cn (weak_family_basis F)"
      unfolding Cn_def by (rule CollectI, rule subset_trans[OF lower sub])
  qed
  hence "Cn (B2 N A) \<subseteq> Cn (Cn (weak_family_basis F))" by (rule Cn_mono)
  thus "Cn (B2 N A) \<subseteq> Cn (weak_family_basis F)" by simp
qed

definition mus_weak_family where
  "mus_weak_family A N = (if satisfiable A then mus_supports A N
    else (\<lambda>n. {n}) ` translate_norms N)"
theorem mus_weak_family_correct:
  assumes "finite A" "finite N"
  shows "Cn (weak_family_basis (mus_weak_family A N)) = Cn (B2 (translate_norms N) (translate A))"
proof (rule weak_family_basis_correct)
  fix S assume s: "S \<in> mus_weak_family A N"
  show "S \<subseteq> translate_norms N \<and> weak (translate A) S"
  proof (cases "satisfiable A")
    case True
    have "S \<in> mus_supports A N" using s True by (simp add: mus_weak_family_def)
    thus ?thesis by (rule mus_supports_sound[OF True])
  next
    case False
    have ss: "S \<in> (\<lambda>n. {n}) ` translate_norms N"
      using s by (simp only: mus_weak_family_def if_not_P[OF False])
    show ?thesis using ss False
      by (auto simp: weak_def Cn_def models_translate satisfiable_def)
  qed
next
  fix S assume sn: "S \<subseteq> translate_norms N" and w: "weak (translate A) S"
  show "\<exists>T\<in>mus_weak_family A N. T \<subseteq> S"
  proof (cases "satisfiable A")
    case True
    show ?thesis using mus_supports_cover[OF assms True sn w] True by (simp add: mus_weak_family_def)
  next
    case False
    obtain n where n: "n \<in> S" using w by (auto simp: weak_def)
    show ?thesis unfolding mus_weak_family_def if_not_P[OF False] using sn n by blast
  qed
qed

section \<open>Executable reconstruction of a MUS basis\<close>

fun support_list where
  "support_list [] = []"
| "support_list (InputClause p # C) = support_list C"
| "support_list (NormClause n # C) = n # support_list C"
lemma support_list_set: "set (support_list C) = norm_support (set C)"
proof (induction C)
  case Nil
  show ?case by (auto simp: norm_support_def)
next
  case (Cons c C)
  show ?case using Cons.IH by (cases c) (auto simp: norm_support_def)
qed
definition mus_query where
  "mus_query A N = map InputClause A @ map NormClause N"
lemma mus_query_set: "set (mus_query A N) = query_set (set A) (set N)"
  by (simp add: mus_query_def query_set_def)

definition mus_B2_with where
  "mus_B2_with enumerate N A = (if prop_sat A then
    map (\<lambda>C. disjunction (map snd (support_list C))) (enumerate (mus_query A N))
    else map snd N)"
definition exec_MUS_B2 where
  "exec_MUS_B2 N A = mus_B2_with exec_muses N A"

lemma support_head_denotation:
  "denote (disjunction (map snd (support_list C))) =
    \<Union>(snd ` translate_norms (norm_support (set C)))"
  by (simp add: denote_disjunction translate_def translate_norms_image image_image support_list_set)
lemma weak_family_singletons:
  "weak_family_basis ((\<lambda>n. {n}) ` N) = heads N"
  by (simp add: weak_family_basis_def heads_def image_image)

lemma mus_B2_with_translation:
  assumes e: "mus_enumerator_correct enumerate"
  shows "translate (set (mus_B2_with enumerate N A)) =
    weak_family_basis (mus_weak_family (set A) (set N))"
proof (cases "prop_sat A")
  case True
  have a: "satisfiable (set A)" using True prop_sat_correct by blast
  have enum0: "set ` set (enumerate (mus_query A N)) =
    {C. C \<subseteq> set (mus_query A N) \<and> is_mus C}"
    by (rule spec[OF e[unfolded mus_enumerator_correct_def]])
  have enum: "set ` set (enumerate (mus_query A N)) =
    {C. C \<subseteq> query_set (set A) (set N) \<and> is_mus C}"
    using enum0 by (simp only: mus_query_set)
  show ?thesis
    unfolding mus_B2_with_def if_P[OF True] mus_weak_family_def if_P[OF a]
    by (simp add: translate_def mus_supports_def weak_family_basis_def
        enum[symmetric] image_image support_head_denotation)
next
  case False
  have a: "\<not> satisfiable (set A)" using False prop_sat_correct by blast
  show ?thesis
    unfolding mus_B2_with_def if_not_P[OF False] mus_weak_family_def if_not_P[OF a]
    by (simp add: weak_family_singletons translated_heads)
qed

theorem mus_B2_with_correct:
  assumes "mus_enumerator_correct enumerate"
  shows "Cn (translate (set (mus_B2_with enumerate N A))) = out2 (translate_norms (set N)) (translate (set A))"
  by (simp only: mus_B2_with_translation[OF assms] mus_weak_family_correct[OF finite_set finite_set] B2_correct)
theorem exec_MUS_B2_correct:
  "Cn (translate (set (exec_MUS_B2 N A))) = out2 (translate_norms (set N)) (translate (set A))"
  unfolding exec_MUS_B2_def by (rule mus_B2_with_correct[OF concrete_mus_enumerator])

theorem exec_MUS_B2_refines:
  "Cn (translate (set (exec_MUS_B2 N A))) = Cn (translate (set (exec_B2 N A)))"
  by (simp only: exec_MUS_B2_correct exec_B2_correct B2_correct)

section \<open>Replacing the weak-basis backend\<close>

fun mus_basis where
  "mus_basis Simple N A = exec_B1 N A"
| "mus_basis Basic N A = exec_MUS_B2 N A"
| "mus_basis Reusable N A = exec_B3 N A"
| "mus_basis Basic_Reusable N A = exec_MUS_B2 N (A @ exec_material N)"

theorem mus_basis_correct:
  "Cn (translate (set (mus_basis mode N A))) =
    io_output mode (translate_norms (set N)) (translate (set A))"
proof -
  have f: "finite (translate_norms (set N))" by (simp add: translate_norms_def)
  show ?thesis by (cases mode)
    (simp_all add: exec_B1_correct B1_correct exec_MUS_B2_correct exec_B3_correct
      B3_correct[OF f] exec_material_correct out4_reduction)
qed

definition mus_effective_basis where
  "mus_effective_basis through mode N A = (if through then
    exec_effective_basis True mode N A else mus_basis mode N A)"
theorem mus_effective_basis_correct:
  "Cn (translate (set (mus_effective_basis through mode N A))) =
    effective_output through mode (translate_norms (set N)) (translate (set A))"
proof -
  have f: "finite (translate_norms (set N))" by (simp add: translate_norms_def)
  show ?thesis by (cases through)
    (simp_all add: mus_effective_basis_def exec_effective_basis_correct
      effective_basis_correct[OF f] mus_basis_correct effective_output_def)
qed

definition mus_decide where
  "mus_decide through mode N A p = exec_entails (mus_effective_basis through mode N A) p"
theorem mus_decide_refines:
  "mus_decide through mode N A p = exec_decide through mode N A p"
  by (simp only: mus_decide_def exec_entails_correct mus_effective_basis_correct exec_decide_correct)

theorem mus_decide_correct:
  "mus_decide through mode N A p \<longleftrightarrow>
    denote p \<in> effective_output through mode (translate_norms (set N)) (translate (set A))"
  by (simp only: mus_decide_refines exec_decide_correct)

lemma same_closure_sat:
  "Cn B = Cn D \<Longrightarrow> sat (B \<union> C) = sat (D \<union> C)"
  using sat_Cn_union by metis

definition mus_consistent where
  "mus_consistent through mode A C N = prop_sat (mus_effective_basis through mode N A @ C)"
lemma mus_consistent_refines:
  "mus_consistent through mode A C N = exec_consistent through mode A C N"
proof -
  have f: "finite (translate_norms (set N))" by (simp add: translate_norms_def)
  show ?thesis
    unfolding mus_consistent_def exec_consistent_def prop_sat_correct satisfiable_connection translate_append
    by (rule same_closure_sat)
       (simp only: mus_effective_basis_correct exec_effective_basis_correct effective_basis_correct[OF f])
qed

definition mus_family where
  "mus_family through mode N A C = exec_maximals
    (exec_descend (length N) (mus_consistent through mode A C) N)"
theorem mus_family_refines:
  "mus_family through mode N A C = exec_family through mode N A C"
  by (simp add: mus_family_def exec_family_def mus_consistent_refines[abs_def])
theorem mus_family_correct:
  "family_translation (mus_family through mode N A C) =
    maxfamily (effective_output through mode) (translate_norms (set N)) (translate (set A)) (translate (set C))"
  by (simp only: mus_family_refines exec_family_correct)

definition mus_credulous where
  "mus_credulous through mode N A C p = list_ex
    (\<lambda>M. mus_decide through mode M A p) (mus_family through mode N A C)"
definition mus_skeptical where
  "mus_skeptical through mode N A C p = list_all
    (\<lambda>M. mus_decide through mode M A p) (mus_family through mode N A C)"
lemma mus_credulous_refines:
  "mus_credulous through mode N A C p = exec_credulous through mode N A C p"
  by (simp add: mus_credulous_def exec_credulous_def mus_decide_refines mus_family_refines)
lemma mus_skeptical_refines:
  "mus_skeptical through mode N A C p = exec_skeptical through mode N A C p"
  by (simp add: mus_skeptical_def exec_skeptical_def mus_decide_refines mus_family_refines)

theorem mus_credulous_correct:
  "mus_credulous through mode N A C p \<longleftrightarrow>
    denote p \<in> credulous (effective_output through mode)
      (maxfamily (effective_output through mode) (translate_norms (set N))
        (translate (set A)) (translate (set C))) (translate (set A))"
  by (simp only: mus_credulous_refines exec_credulous_correct)
theorem mus_skeptical_correct:
  "mus_skeptical through mode N A C p \<longleftrightarrow>
    denote p \<in> skeptical (effective_output through mode)
      (maxfamily (effective_output through mode) (translate_norms (set N))
        (translate (set A)) (translate (set C))) (translate (set A))"
  by (simp only: mus_skeptical_refines exec_skeptical_correct)

section \<open>Exportable concrete entry points\<close>

definition muses_bool :: "bool mus_item list \<Rightarrow> bool mus_item list list" where
  "muses_bool = exec_muses"
definition mus_B2_bool :: "(bool pformula \<times> bool pformula) list \<Rightarrow>
    bool pformula list \<Rightarrow> bool pformula list" where
  "mus_B2_bool = exec_MUS_B2"
definition mus_decide_bool :: "bool \<Rightarrow> io_mode \<Rightarrow>
    (bool pformula \<times> bool pformula) list \<Rightarrow> bool pformula list \<Rightarrow> bool pformula \<Rightarrow> bool" where
  "mus_decide_bool = mus_decide"
definition mus_family_bool :: "bool \<Rightarrow> io_mode \<Rightarrow>
    (bool pformula \<times> bool pformula) list \<Rightarrow> bool pformula list \<Rightarrow>
    bool pformula list \<Rightarrow> (bool pformula \<times> bool pformula) list list" where
  "mus_family_bool = mus_family"
definition mus_credulous_bool :: "bool \<Rightarrow> io_mode \<Rightarrow>
    (bool pformula \<times> bool pformula) list \<Rightarrow> bool pformula list \<Rightarrow>
    bool pformula list \<Rightarrow> bool pformula \<Rightarrow> bool" where
  "mus_credulous_bool = mus_credulous"
definition mus_skeptical_bool :: "bool \<Rightarrow> io_mode \<Rightarrow>
    (bool pformula \<times> bool pformula) list \<Rightarrow> bool pformula list \<Rightarrow>
    bool pformula list \<Rightarrow> bool pformula \<Rightarrow> bool" where
  "mus_skeptical_bool = mus_skeptical"

lemma mus_regressions:
  "\<not> mus_decide False Basic [] [Bottom] (Bottom :: bool pformula)"
  "mus_decide False Basic [(Atom False, Atom True), (Atom False, Neg (Atom True))] [Atom False] Bottom"
  "mus_decide False Basic [(Atom False, Atom True), (Neg (Atom False), Atom True)] [] (Atom True)"
  by code_simp+

export_code exec_decide_bool exec_credulous_bool exec_skeptical_bool
  mus_decide mus_family mus_credulous mus_skeptical exec_MUS_B2 exec_muses
  muses_bool mus_B2_bool mus_decide_bool mus_family_bool mus_credulous_bool mus_skeptical_bool
  InputClause NormClause Atom Bottom Neg Conj Disj Simple Basic Reusable Basic_Reusable
  in SML module_name IO_MUS_Engine file_prefix "io_mus_engine"
export_code mus_decide_bool mus_family_bool mus_credulous_bool mus_skeptical_bool checking SML

section \<open>Executable preference selection over the MUS engine\<close>

lemma exec_prefer_refines:
  assumes bridge: "\<And>M K. better M K = R (translate_norms (set M)) (translate_norms (set K))"
  shows "family_translation (exec_prefer better F) = preferred_sets R (family_translation F)"
  unfolding family_translation_def exec_prefer_def set_filter list_ex_iff bridge
  by (rule preferred_image)

definition exec_preferred_family where
  "exec_preferred_family better through mode N A C = exec_prefer better (mus_family through mode N A C)"
theorem exec_preferred_family_correct:
  assumes bridge: "\<And>M K. better M K = R (translate_norms (set M)) (translate_norms (set K))"
  shows "family_translation (exec_preferred_family better through mode N A C) =
    preferred_family R (effective_output through mode) (translate_norms (set N)) (translate (set A)) (translate (set C))"
proof -
  have h: "family_translation (exec_prefer better (mus_family through mode N A C)) =
    preferred_sets R (family_translation (mus_family through mode N A C))"
    by (rule exec_prefer_refines) (rule bridge)
  show ?thesis unfolding exec_preferred_family_def
    using h by (simp only: mus_family_correct preferred_family_selector)
qed

definition exec_preferred_credulous where
  "exec_preferred_credulous better through mode N A C p = list_ex
    (\<lambda>M. mus_decide through mode M A p) (exec_preferred_family better through mode N A C)"
definition exec_preferred_skeptical where
  "exec_preferred_skeptical better through mode N A C p = list_all
    (\<lambda>M. mus_decide through mode M A p) (exec_preferred_family better through mode N A C)"

theorem exec_preferred_credulous_correct:
  assumes bridge: "\<And>M K. better M K = R (translate_norms (set M)) (translate_norms (set K))"
  shows "exec_preferred_credulous better through mode N A C p \<longleftrightarrow>
    denote p \<in> preferred_credulous R (effective_output through mode)
      (translate_norms (set N)) (translate (set A)) (translate (set C))"
proof -
  have fam: "family_translation (exec_preferred_family better through mode N A C) =
    preferred_family R (effective_output through mode) (translate_norms (set N)) (translate (set A)) (translate (set C))"
    by (rule exec_preferred_family_correct) (rule bridge)
  have "exec_preferred_credulous better through mode N A C p \<longleftrightarrow>
    denote p \<in> credulous (effective_output through mode)
      (family_translation (exec_preferred_family better through mode N A C)) (translate (set A))"
    by (auto simp: exec_preferred_credulous_def list_ex_iff mus_decide_correct credulous_def family_translation_def)
  thus ?thesis by (simp only: fam preferred_credulous_def)
qed

theorem exec_preferred_skeptical_correct:
  assumes bridge: "\<And>M K. better M K = R (translate_norms (set M)) (translate_norms (set K))"
  shows "exec_preferred_skeptical better through mode N A C p \<longleftrightarrow>
    denote p \<in> preferred_skeptical R (effective_output through mode)
      (translate_norms (set N)) (translate (set A)) (translate (set C))"
proof -
  have fam: "family_translation (exec_preferred_family better through mode N A C) =
    preferred_family R (effective_output through mode) (translate_norms (set N)) (translate (set A)) (translate (set C))"
    by (rule exec_preferred_family_correct) (rule bridge)
  have "exec_preferred_skeptical better through mode N A C p \<longleftrightarrow>
    denote p \<in> skeptical (effective_output through mode)
      (family_translation (exec_preferred_family better through mode N A C)) (translate (set A))"
    by (auto simp: exec_preferred_skeptical_def list_all_iff mus_decide_correct skeptical_def family_translation_def)
  thus ?thesis by (simp only: fam preferred_skeptical_def)
qed

section \<open>A concrete preference and regression examples\<close>

definition exec_favor where
  "exec_favor n M K = (exec_norm_subset [n] K \<longrightarrow> exec_norm_subset [n] M)"
lemma exec_favor_correct:
  "exec_favor n M K = favor_norm (norm_denotation n) (translate_norms (set M)) (translate_norms (set K))"
  by (simp add: exec_favor_def favor_norm_def exec_norm_subset_correct translate_norms_image)

lemma preferred_regressions:
  "exec_preferred_skeptical (exec_favor (Neg Bottom, Atom False)) False Simple
    [(Neg Bottom, Atom False), (Neg Bottom, Neg (Atom False))] [] [] (Atom False)"
  "\<not> exec_preferred_credulous (exec_favor (Neg Bottom, Atom False)) False Simple
    [(Neg Bottom, Atom False), (Neg Bottom, Neg (Atom False))] [] [] (Neg (Atom False))"
  "\<not> exec_preferred_skeptical (\<lambda>_ _. True) False Simple
    [(Neg Bottom, Atom False), (Neg Bottom, Neg (Atom False))] [] [] (Atom False)"
  by code_simp+

section \<open>Standalone preferred-query entry points\<close>

definition preferred_family_bool ::
    "(((bool pformula \<times> bool pformula) list) \<Rightarrow>
      ((bool pformula \<times> bool pformula) list) \<Rightarrow> bool) \<Rightarrow>
     bool \<Rightarrow> io_mode \<Rightarrow> (bool pformula \<times> bool pformula) list \<Rightarrow>
     bool pformula list \<Rightarrow> bool pformula list \<Rightarrow>
     (bool pformula \<times> bool pformula) list list" where
  "preferred_family_bool = exec_preferred_family"
definition preferred_credulous_bool ::
    "(((bool pformula \<times> bool pformula) list) \<Rightarrow>
      ((bool pformula \<times> bool pformula) list) \<Rightarrow> bool) \<Rightarrow>
     bool \<Rightarrow> io_mode \<Rightarrow> (bool pformula \<times> bool pformula) list \<Rightarrow>
     bool pformula list \<Rightarrow> bool pformula list \<Rightarrow> bool pformula \<Rightarrow> bool" where
  "preferred_credulous_bool = exec_preferred_credulous"
definition preferred_skeptical_bool ::
    "(((bool pformula \<times> bool pformula) list) \<Rightarrow>
      ((bool pformula \<times> bool pformula) list) \<Rightarrow> bool) \<Rightarrow>
     bool \<Rightarrow> io_mode \<Rightarrow> (bool pformula \<times> bool pformula) list \<Rightarrow>
     bool pformula list \<Rightarrow> bool pformula list \<Rightarrow> bool pformula \<Rightarrow> bool" where
  "preferred_skeptical_bool = exec_preferred_skeptical"
definition favor_bool :: "(bool pformula \<times> bool pformula) \<Rightarrow>
    (bool pformula \<times> bool pformula) list \<Rightarrow>
    (bool pformula \<times> bool pformula) list \<Rightarrow> bool" where
  "favor_bool = exec_favor"

export_code preferred_family_bool preferred_credulous_bool preferred_skeptical_bool favor_bool
  exec_preferred_family exec_preferred_credulous exec_preferred_skeptical
  mus_credulous_bool mus_skeptical_bool
  Atom Bottom Neg Conj Disj Simple Basic Reusable Basic_Reusable
  in SML module_name IO_Preferred_Engine file_prefix "io_preferred_engine"
export_code preferred_family_bool preferred_credulous_bool preferred_skeptical_bool checking SML

end
