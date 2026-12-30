theory IO_Constrained
  imports IO_Automation
begin

section \<open>Certified maximal consistent norm selection\<close>

text \<open>A set of norms is feasible if its output is consistent with the
constraints. The search deletes one norm at a time and stops at the first
feasible set on each branch. Another branch may yield a feasible proper
superset, so the final maximality test compares candidates across branches.\<close>

fun descend :: "nat \<Rightarrow> ('n set \<Rightarrow> bool) \<Rightarrow> 'n set \<Rightarrow> 'n set set" where
  "descend 0 ok M = (if ok M then {M} else {})"
| "descend (Suc k) ok M =
    (if ok M then {M} else \<Union>{descend k ok (M - {n}) |n. n \<in> M})"

lemma descend_Suc_image:
  "descend (Suc k) ok M = (if ok M then {M}
    else \<Union>((\<lambda>n. descend k ok (M - {n})) ` M))"
  by (auto simp: image_iff)


definition maximals where
  "maximals F = {M\<in>F. \<not> (\<exists>K\<in>F. M \<subset> K)}"
definition select where
  "select ok N = maximals (descend (card N) ok N)"
definition maxfamily where
  "maxfamily out N A C = maximals {M. M \<subseteq> N \<and> sat (out M A \<union> C)}"

lemma descend_sound:
  "M \<in> descend k ok N \<Longrightarrow> M \<subseteq> N \<and> ok M"
  proof (induction k arbitrary: N)
  case 0
  thus ?case by (auto split: if_splits)
next
  case (Suc k)
  show ?case
  proof (cases "ok N")
    case True
    with Suc.prems show ?thesis by simp
  next
    case False
    with Suc.prems obtain n where n: "n \<in> N" "M \<in> descend k ok (N - {n})"
      by auto
    have "M \<subseteq> N - {n} \<and> ok M" using Suc.IH n by blast
    thus ?thesis by blast
  qed
qed

lemma descend_covers:
  assumes "finite N" "card N \<le> k" "X \<subseteq> N" "ok X"
  shows "\<exists>M\<in>descend k ok N. X \<subseteq> M"
  using assms
proof (induction k arbitrary: N)
  case 0
  hence "N = {}" by simp
  thus ?case using 0 by auto
next
  case (Suc k)
  show ?case
  proof (cases "ok N")
    case True
    thus ?thesis using Suc.prems(3) by simp
  next
    case False
    have nx: "\<not> N \<subseteq> X"
    proof
      assume "N \<subseteq> X"
      hence "N = X" using Suc.prems(3) by (rule subset_antisym)
      thus False using False Suc.prems(4) by simp
    qed
    obtain n where n: "n \<in> N" "n \<notin> X" using nx by auto
    have c: "card (N - {n}) \<le> k" using Suc.prems n by simp
    have fn: "finite (N - {n})" using Suc.prems(1) by simp
    have xs: "X \<subseteq> N - {n}" using Suc.prems(3) n by blast
    obtain M where m: "M \<in> descend k ok (N - {n})" "X \<subseteq> M"
      using Suc.IH[OF fn c xs Suc.prems(4)] by blast
    have mm: "M \<in> descend (Suc k) ok N" using m(1) n False by auto
    show ?thesis using mm m(2) by blast
  qed
qed

theorem maximals_coverage_correct:
  assumes sound: "D \<subseteq> F"
    and cover: "\<And>X. X \<in> F \<Longrightarrow> \<exists>M\<in>D. X \<subseteq> M"
  shows "maximals D = maximals F"
proof -
  show "maximals D = maximals F"
  proof (rule subset_antisym)
    show "maximals D \<subseteq> maximals F"
    proof
      fix M assume md: "M \<in> maximals D"
      have mf: "M \<in> F" using md sound unfolding maximals_def by blast
      have no: "\<not> (\<exists>K\<in>F. M \<subset> K)"
      proof
        assume "\<exists>K\<in>F. M \<subset> K"
        then obtain K where k: "K \<in> F" "M \<subset> K" by blast
        obtain L where l: "L \<in> D" "K \<subseteq> L" using cover[OF k(1)] by blast
        have "M \<subset> L" by (rule psubset_subset_trans[OF k(2) l(2)])
        thus False using md l(1) unfolding maximals_def by blast
      qed
      show "M \<in> maximals F" using mf no unfolding maximals_def by simp
    qed
    show "maximals F \<subseteq> maximals D"
    proof
      fix M assume mf: "M \<in> maximals F"
      have mem: "M \<in> F" using mf unfolding maximals_def by simp
      obtain L where l: "L \<in> D" "M \<subseteq> L" using cover[OF mem] by blast
      have lf: "L \<in> F" using l sound by blast
      have "M = L" using mf lf l(2) unfolding maximals_def by blast
      hence md: "M \<in> D" using l by simp
      have no: "\<not> (\<exists>K\<in>D. M \<subset> K)"
        using mf sound unfolding maximals_def by blast
      show "M \<in> maximals D" using md no unfolding maximals_def by simp
    qed
  qed
qed

theorem maximals_descend_correct:
  assumes "finite N" "card N \<le> k"
  shows "maximals (descend k ok N) = maximals {M. M \<subseteq> N \<and> ok M}"
proof (rule maximals_coverage_correct)
  show "descend k ok N \<subseteq> {M. M \<subseteq> N \<and> ok M}"
    using descend_sound by blast
  show "\<And>X. X \<in> {M. M \<subseteq> N \<and> ok M} \<Longrightarrow> \<exists>M\<in>descend k ok N. X \<subseteq> M"
    using descend_covers[OF assms] by blast
qed

theorem select_correct:
  assumes "finite N"
  shows "select ok N = maximals {M. M \<subseteq> N \<and> ok M}"
  unfolding select_def by (rule maximals_descend_correct[OF assms]) simp

lemma sat_Cn_union: "sat (Cn B \<union> C) = sat (B \<union> C)"
  by (simp add: sat_def models_union)

theorem constrained_selection_correct:
  assumes "finite N" "\<And>M. M \<subseteq> N \<Longrightarrow> Cn (base M A) = out M A"
  shows "select (\<lambda>M. sat (base M A \<union> C)) N = maxfamily out N A C"
proof -
  have eq: "sat (base M A \<union> C) = sat (out M A \<union> C)" if "M \<subseteq> N" for M
    using sat_Cn_union[of "base M A" C] assms(2)[OF that] by simp
  have sets: "{M. M \<subseteq> N \<and> sat (base M A \<union> C)} =
    {M. M \<subseteq> N \<and> sat (out M A \<union> C)}" using eq by auto
  show ?thesis by (simp add: select_correct[OF assms(1)] maxfamily_def sets)
qed

text \<open>Each basis represents the theory of one alternative. A credulous
query must follow from at least one basis and a skeptical query from every
basis. With no alternatives, every credulous query fails and every skeptical
query succeeds.\<close>

definition credulous where "credulous out F A = \<Union>{out M A |M. M \<in> F}"
definition skeptical where "skeptical out F A = \<Inter>{out M A |M. M \<in> F}"

theorem credulous_SAT_correct:
  assumes "\<And>M. M \<in> F \<Longrightarrow> Cn (base M A) = out M A"
  shows "p \<in> credulous out F A \<longleftrightarrow>
    (\<exists>M\<in>F. \<not> sat (base M A \<union> {-p}))"
  using assms entailment_SAT unfolding credulous_def by blast

theorem skeptical_SAT_correct:
  assumes "\<And>M. M \<in> F \<Longrightarrow> Cn (base M A) = out M A"
  shows "p \<in> skeptical out F A \<longleftrightarrow>
    (\<forall>M\<in>F. \<not> sat (base M A \<union> {-p}))"
  using assms entailment_SAT unfolding skeptical_def by blast

text \<open>Taking the deductive closure of each selected basis recovers the
theories to which the aggregation function applies. Aggregating the bases
first would require a separate proof that the resulting basis represents
the same output.\<close>

theorem generalized_output_correct:
  assumes "\<And>M. M \<in> S F \<Longrightarrow> Cn (base M A) = out M A"
  shows "aggregate {Cn (base M A) |M. M \<in> S F} =
    aggregate {out M A |M. M \<in> S F}"
  using assms by (intro arg_cong[where f=aggregate]) blast

end
