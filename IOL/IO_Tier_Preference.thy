theory IO_Tier_Preference
  imports IO_Preferred "HOL-Library.Multiset_Order"
begin

section \<open>Brass lifting of tiered source priorities\<close>

text \<open>A tier lists equally ranked source identifiers. Earlier tiers take
priority, and the first occurrence of an identifier determines its rank.
An unlisted identifier is comparable only with itself.

For a nonempty list of tiers, M is at least as preferred as K if each
identifier in K but absent from M is matched by an equally or more highly
ranked identifier in M but absent from K. One identifier may match several
others. An empty list of tiers makes every pair of alternatives tie, so
preference selection retains the whole family.\<close>

fun tier_rank :: "'a list list \<Rightarrow> 'a \<Rightarrow> nat option" where
  "tier_rank [] x = None"
| "tier_rank (t # ts) x =
    (if List.member t x then Some 0 else map_option Suc (tier_rank ts x))"

definition tier_at_least where
  "tier_at_least ts x y \<longleftrightarrow> x = y \<or>
    (case (tier_rank ts x, tier_rank ts y) of (Some i, Some j) \<Rightarrow> i \<le> j | _ \<Rightarrow> False)"

definition tier_preference where
  "tier_preference ts M K \<longleftrightarrow> ts = [] \<or>
    (\<forall>y\<in>K - M. \<exists>x\<in>M - K. tier_at_least ts x y)"

lemma tier_preference_lost_ranked:
  assumes "ts \<noteq> []" "tier_preference ts M K" "y \<in> K - M"
  shows "tier_rank ts y \<noteq> None"
proof -
  obtain x where "x \<in> M - K" "tier_at_least ts x y"
    using assms unfolding tier_preference_def by blast
  thus ?thesis using assms(3) by (auto simp: tier_at_least_def split: option.splits)
qed

definition exec_tier_preference where
  "exec_tier_preference ts ms ks \<longleftrightarrow> ts = [] \<or>
    list_all (\<lambda>y. List.member ms y \<or>
      list_ex (\<lambda>x. \<not> List.member ks x \<and> tier_at_least ts x y) ms) ks"

theorem exec_tier_preference_correct:
  "exec_tier_preference ts ms ks = tier_preference ts (set ms) (set ks)"
  by (auto simp: exec_tier_preference_def tier_preference_def
      list_all_iff list_ex_iff)

text \<open>The lifted comparison can fail transitivity even among alternatives
that are pairwise incomparable by inclusion. With tiers [[0,1],[2],[3]],
the tie between 0 and 1 lets {0,3} match {1} and {1} match {0,2}. Comparing
{0,3} directly with {0,2} cancels the shared 0, leaving 3 unable to match 2.\<close>

lemma tier_preference_nontransitive_example:
  "let ts = [[0::nat,1],[2],[3]]; x = [0,3]; y = [1]; z = [0,2] in
     tier_preference ts (set x) (set y) \<and> tier_preference ts (set y) (set z)
     \<and> \<not> tier_preference ts (set x) (set z)"
  unfolding Let_def exec_tier_preference_correct[symmetric]
  by (simp add: exec_tier_preference_def tier_at_least_def)

section \<open>Strict improvement on finite alternatives\<close>

text \<open>Suppose M strictly dominates K. Every unranked identifier in K must
also belong to M. At least one identifier gained in M has no match among
the identifiers lost from K. For this proof, give unranked identifiers a
higher score than any ranked identifier. The unmatched gain then scores
higher than every loss, so the multiset of scores strictly increases.
A finite nonempty family of finite alternatives thus has an undominated
member.\<close>

definition tier_score :: "'a list list \<Rightarrow> 'a \<Rightarrow> int" where
  "tier_score ts x = (case tier_rank ts x of None \<Rightarrow> 1 | Some r \<Rightarrow> - int r)"

definition tier_scores where
  "tier_scores ts M = image_mset (tier_score ts) (mset_set M)"

lemma tier_scores_split:
  assumes "finite M"
  shows "tier_scores ts M = tier_scores ts (M \<inter> K) + tier_scores ts (M - K)"
proof -
  have "mset_set ((M \<inter> K) \<union> (M - K)) = mset_set (M \<inter> K) + mset_set (M - K)"
    by (rule mset_set_Union) (use assms in auto)
  moreover have "(M \<inter> K) \<union> (M - K) = M" by blast
  ultimately show ?thesis by (simp add: tier_scores_def)
qed

theorem strict_tier_preference_increases:
  assumes "finite M" "finite K" "tier_preference ts M K" "\<not> tier_preference ts K M"
  shows "tier_scores ts K < tier_scores ts M"
proof -
  obtain x where x: "x \<in> M - K" "\<forall>y\<in>K - M. \<not> tier_at_least ts y x"
    using assms(4) by (auto simp: tier_preference_def)
  have greater: "tier_score ts y < tier_score ts x" if y: "y \<in> K - M" for y
  proof -
    have "ts \<noteq> []" using assms(4) unfolding tier_preference_def by blast
    hence ranked: "tier_rank ts y \<noteq> None" by (rule tier_preference_lost_ranked[OF _ assms(3) y])
    have "\<not> tier_at_least ts y x" using x(2) y by blast
    thus ?thesis using ranked
      by (cases "tier_rank ts y"; cases "tier_rank ts x")
         (auto simp: tier_score_def tier_at_least_def)
  qed
  have "tier_scores ts (K - M) < tier_scores ts (M - K)"
    apply (rule ex_gt_imp_less_multiset)
    apply (rule exI[of _ "tier_score ts x"])
    using assms(1,2) x(1) greater by (auto simp: tier_scores_def)
  thus ?thesis using tier_scores_split[OF assms(1), of ts K]
      tier_scores_split[OF assms(2), of ts M]
    by (metis Int_commute add_strict_left_mono)
qed

theorem tier_preferred_sets_nonempty:
  assumes "finite F" "F \<noteq> {}" "\<And>M. M \<in> F \<Longrightarrow> finite M"
  shows "preferred_sets (tier_preference ts) F \<noteq> {}"
proof -
  let ?scores = "tier_scores ts ` F"
  have "Max ?scores \<in> ?scores" by (rule Max_in) (use assms(1,2) in auto)
  then obtain M where m: "M \<in> F" "tier_scores ts M = Max ?scores" by (auto simp only: image_iff)
  have "\<not> (tier_preference ts K M \<and> \<not> tier_preference ts M K)" if "K \<in> F" for K
  proof -
    have "tier_scores ts K \<le> Max ?scores" by (rule Max_ge) (use assms(1) that in auto)
    hence "tier_scores ts K \<le> tier_scores ts M" by (simp only: m(2))
    thus ?thesis using strict_tier_preference_increases[OF assms(3)[OF that] assms(3)[OF m(1)], of ts] by (meson not_less)
  qed
  with m show ?thesis unfolding preferred_sets_def by blast
qed

section \<open>Arbitrary maximal families with finitely many ranked IDs\<close>

text \<open>Only finitely many identifiers occur in the tiers. Consider a
nonempty family of maximal feasible alternatives. They form an antichain
under inclusion even if the norm set is infinite. For each alternative,
collect the ranked parts of all alternatives containing its unranked part.
Strictly enlarging the unranked part shrinks this finite collection because
retaining the original ranked part would produce a proper superset of the
original alternative.

We can therefore choose a maximal unranked part. Any alternative strictly
dominating one with that part must have the same unranked part. It suffices
to find an undominated member among the finitely many possible ranked parts
in this group.\<close>

lemma maximal_unranked_part:
  assumes fin: "finite D" and ne: "F \<noteq> {}"
    and antichain: "\<And>M K. M \<in> F \<Longrightarrow> K \<in> F \<Longrightarrow> M \<subseteq> K \<Longrightarrow> M = K"
  obtains M where "M \<in> F" "\<And>K. K \<in> F \<Longrightarrow> M - D \<subseteq> K - D \<Longrightarrow> M - D = K - D"
proof -
  let ?parts = "\<lambda>M. (\<lambda>K. K \<inter> D) ` {K\<in>F. M - D \<subseteq> K - D}"
  have "?parts ` F \<subseteq> Pow (Pow D)" by auto
  hence "finite (?parts ` F)" by (rule finite_subset) (simp add: fin)
  then obtain P where p: "P \<in> ?parts ` F" "\<forall>Q\<in>?parts ` F. Q \<subseteq> P \<longrightarrow> P = Q"
    using finite_has_minimal[of "?parts ` F"] ne by auto
  from p(1) obtain M where m: "M \<in> F" "P = ?parts M" by (elim imageE)
  show thesis
  proof (rule that[OF m(1)])
    fix K assume k: "K \<in> F" "M - D \<subseteq> K - D"
    have "?parts K \<subseteq> ?parts M" using k(2) by (auto intro: subset_trans)
    hence same: "?parts M = ?parts K" using p(2) m(2) k(1) by blast
    have "M \<inter> D \<in> ?parts M" using m(1) by (auto simp: image_iff)
    hence "M \<inter> D \<in> ?parts K" by (simp only: same)
    then obtain L where l: "L \<in> F" "K - D \<subseteq> L - D" "M \<inter> D = L \<inter> D"
      by (auto simp only: image_iff mem_Collect_eq)
    have "M \<subseteq> L" using k(2) l(2,3) by blast
    hence "M = L" by (rule antichain[OF m(1) l(1)])
    with k(2) l(2) show "M - D = K - D" by blast
  qed
qed

lemma tier_rank_unlisted:
  "tier_rank ts y = None \<longleftrightarrow> y \<notin> set (concat ts)"
  by (induction ts) (auto split: option.splits)

theorem tier_preferred_family_nonempty:
  assumes ne: "maxfamily out N A C \<noteq> {}"
  shows "preferred_family (tier_preference ts) out N A C \<noteq> {}"
proof (cases "ts = []")
  case True
  thus ?thesis using ne by (simp add: preferred_family_selector tier_preference_def preferred_sets_def)
next
  case False
  let ?F = "maxfamily out N A C"
  let ?D = "set (concat ts)"
  have antichain: "M = K" if "M \<in> ?F" "K \<in> ?F" "M \<subseteq> K" for M K
    using that unfolding maxfamily_def maximals_def by blast
  obtain B where b: "B \<in> ?F"
      "\<And>K. K \<in> ?F \<Longrightarrow> B - ?D \<subseteq> K - ?D \<Longrightarrow> B - ?D = K - ?D"
    using maximal_unranked_part[where D="?D", OF finite_set ne antichain] by metis
  let ?group = "{M\<in>?F. M - ?D = B - ?D}"
  let ?part = "\<lambda>M. M \<inter> ?D"
  let ?G = "?part ` ?group"
  have "?G \<subseteq> Pow ?D" by auto
  hence fin: "finite ?G" by (rule finite_subset) simp
  have nonempty: "?G \<noteq> {}" using b(1) by auto
  have "preferred_sets (tier_preference ts) ?G \<noteq> {}"
    by (rule tier_preferred_sets_nonempty[OF fin nonempty]) auto
  then obtain P where p: "P \<in> preferred_sets (tier_preference ts) ?G" by blast
  hence "P \<in> ?G" unfolding preferred_sets_def by simp
  then obtain M where m: "M \<in> ?group" "P = ?part M" by (elim imageE)
  have undominated: "\<not> (tier_preference ts K M \<and> \<not> tier_preference ts M K)" if k: "K \<in> ?F" for K
  proof
    assume strict: "tier_preference ts K M \<and> \<not> tier_preference ts M K"
    have keep: "M - ?D \<subseteq> K - ?D"
    proof
      fix y assume y: "y \<in> M - ?D"
      hence unlisted: "tier_rank ts y = None" by (simp add: tier_rank_unlisted)
      have "y \<notin> M - K" using tier_preference_lost_ranked[OF False strict[THEN conjunct1]] unlisted by blast
      hence "y \<in> K" using y by blast
      thus "y \<in> K - ?D" using y by simp
    qed
    have same: "M - ?D = K - ?D" using b(2)[OF k] keep m(1) by auto
    have diffs: "?part K - ?part M = K - M" "?part M - ?part K = M - K"
      using same by blast+
    have "?part K \<in> ?G" using k same m(1) by (auto simp: image_iff)
    moreover have "tier_preference ts (?part K) (?part M) \<and> \<not> tier_preference ts (?part M) (?part K)"
      using strict by (simp only: tier_preference_def diffs; blast)
    ultimately show False using p unfolding m(2) preferred_sets_def by blast
  qed
  show ?thesis using m(1) undominated unfolding preferred_family_selector preferred_sets_def by blast
qed

end
