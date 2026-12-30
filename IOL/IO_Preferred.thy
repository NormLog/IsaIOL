theory IO_Preferred
  imports IO_Certified
begin

section \<open>General output and preference selection\<close>

text \<open>The relation R compares alternatives, each a set of norms. R M K
means that M is at least as preferred as K. An alternative K strictly
dominates M if R K M holds and R M K fails. The selector keeps exactly the
alternatives that no other member of the family strictly dominates. This
definition requires no particular lifting of priorities on individual norms.

General output first selects alternatives from the maximal feasible family
and then aggregates their output theories. Credulous output takes their
union and skeptical output their intersection.\<close>

definition gout where
  "gout N A C out selector aggregate =
    aggregate ((\<lambda>M. out M A) ` selector (maxfamily out N A C))"
definition preferred_sets where
  "preferred_sets R F = {M\<in>F. \<not> (\<exists>K\<in>F. R K M \<and> \<not> R M K)}"
definition preferred_family where
  "preferred_family R out N A C =
    {M\<in>maxfamily out N A C. \<forall>K\<in>maxfamily out N A C. R K M \<longrightarrow> R M K}"
definition preferred_output where
  "preferred_output R aggregate out N A C =
    aggregate ((\<lambda>M. out M A) ` preferred_family R out N A C)"

lemma preferred_family_selector:
  "preferred_family R out N A C = preferred_sets R (maxfamily out N A C)"
  by (auto simp: preferred_family_def preferred_sets_def)
theorem preferred_output_is_gout:
  "preferred_output R aggregate out N A C =
    gout N A C out (preferred_sets R) aggregate"
  by (simp add: preferred_output_def preferred_family_selector gout_def)

definition preferred_credulous where
  "preferred_credulous R out N A C = credulous out (preferred_family R out N A C) A"
definition preferred_skeptical where
  "preferred_skeptical R out N A C = skeptical out (preferred_family R out N A C) A"
theorem preferred_credulous_is_gout:
  "preferred_credulous R out N A C = gout N A C out (preferred_sets R) Union"
  by (simp add: preferred_credulous_def preferred_family_selector gout_def credulous_def setcompr_eq_image)
theorem preferred_skeptical_is_gout:
  "preferred_skeptical R out N A C = gout N A C out (preferred_sets R) Inter"
  by (simp add: preferred_skeptical_def preferred_family_selector gout_def skeptical_def setcompr_eq_image)
lemma ordinary_credulous_is_gout:
  "credulous out (maxfamily out N A C) A = gout N A C out id Union"
  by (simp add: gout_def credulous_def setcompr_eq_image)
lemma ordinary_skeptical_is_gout:
  "skeptical out (maxfamily out N A C) A = gout N A C out id Inter"
  by (simp add: gout_def skeptical_def setcompr_eq_image)

lemma preferred_sets_subset: "preferred_sets R F \<subseteq> F"
  by (auto simp: preferred_sets_def)
lemma preferred_sets_indifferent [simp]: "preferred_sets (\<lambda>_ _. True) F = F"
  by (auto simp: preferred_sets_def)
lemma preferred_without_preferences:
  "preferred_credulous (\<lambda>_ _. True) out N A C = credulous out (maxfamily out N A C) A"
  "preferred_skeptical (\<lambda>_ _. True) out N A C = skeptical out (maxfamily out N A C) A"
  by (simp_all add: preferred_credulous_def preferred_skeptical_def preferred_family_selector)
lemma preferred_aggregation_bounds:
  "preferred_credulous R out N A C \<subseteq> credulous out (maxfamily out N A C) A"
  "skeptical out (maxfamily out N A C) A \<subseteq> preferred_skeptical R out N A C"
  by (auto simp: preferred_credulous_def preferred_skeptical_def preferred_family_def
      credulous_def skeptical_def)
lemma preferred_family_sound:
  "M \<in> preferred_family R out N A C \<Longrightarrow> M \<subseteq> N \<and> sat (out M A \<union> C)"
  by (auto simp: preferred_family_def maxfamily_def maximals_def)
lemma preferred_empty_family:
  "maxfamily out N A C = {} \<Longrightarrow> preferred_credulous R out N A C = {}"
  "maxfamily out N A C = {} \<Longrightarrow> preferred_skeptical R out N A C = UNIV"
  by (simp_all add: preferred_credulous_def preferred_skeptical_def preferred_family_def
      credulous_def skeptical_def)
lemma preferred_credulous_member:
  "p \<in> preferred_credulous R out N A C \<longleftrightarrow>
    (\<exists>M\<in>preferred_family R out N A C. p \<in> out M A)"
  by (auto simp: preferred_credulous_def credulous_def)
lemma preferred_skeptical_member:
  "p \<in> preferred_skeptical R out N A C \<longleftrightarrow>
    (\<forall>M\<in>preferred_family R out N A C. p \<in> out M A)"
  by (auto simp: preferred_skeptical_def skeptical_def)

section \<open>Preorders and an optional norm-level lifting\<close>

definition pointwise_lift where
  "pointwise_lift r M K \<longleftrightarrow> (\<forall>k\<in>K. \<exists>m\<in>M. r m k)"
lemma pointwise_lift_refl:
  "reflp r \<Longrightarrow> reflp (pointwise_lift r)"
  unfolding reflp_def pointwise_lift_def by blast
lemma pointwise_lift_trans:
  "transp r \<Longrightarrow> transp (pointwise_lift r)"
  unfolding transp_def pointwise_lift_def by blast

theorem preferred_sets_nonempty:
  assumes f: "finite F" and ne: "F \<noteq> {}" and r: "reflp R" and t: "transp R"
  shows "preferred_sets R F \<noteq> {}"
proof -
  let ?cone = "\<lambda>M. {K\<in>F. R M K}"
  have fc: "finite (?cone ` F)" using f by simp
  have nc: "?cone ` F \<noteq> {}" using ne by simp
  obtain D where d: "D \<in> ?cone ` F" "\<forall>E\<in>?cone ` F. D \<subseteq> E \<longrightarrow> D = E"
    using finite_has_maximal[OF fc nc] by blast
  obtain M where m: "M \<in> F" "D = ?cone M" using d(1) by blast
  have best: "\<not> (\<exists>K\<in>F. R K M \<and> \<not> R M K)"
  proof
    assume "\<exists>K\<in>F. R K M \<and> \<not> R M K"
    then obtain K where k: "K \<in> F" "R K M" "\<not> R M K" by blast
    have sub: "?cone M \<subseteq> ?cone K" using t k(2) unfolding transp_def by blast
    have eq: "?cone M = ?cone K" using d(2) m k(1) sub by blast
    have "K \<in> ?cone K" using r k(1) by (simp add: reflp_def)
    thus False using eq k(3) by blast
  qed
  have "M \<in> preferred_sets R F" using m(1) best by (simp add: preferred_sets_def)
  thus ?thesis by blast
qed

lemma finite_maxfamily:
  "finite N \<Longrightarrow> finite (maxfamily out N A C)"
  by (rule finite_subset[of _ "Pow N"]) (auto simp: maxfamily_def maximals_def)
theorem preferred_family_nonempty:
  assumes "finite N" "maxfamily out N A C \<noteq> {}" "reflp R" "transp R"
  shows "preferred_family R out N A C \<noteq> {}"
  unfolding preferred_family_selector
  by (rule preferred_sets_nonempty[OF finite_maxfamily[OF assms(1)] assms(2-4)])

section \<open>Correct representation of general and preferred output\<close>

theorem gout_representation_correct:
  assumes correct: "\<And>M. M \<in> selector (maxfamily out N A C) \<Longrightarrow> Cn (base M A) = out M A"
  shows "aggregate ((\<lambda>M. Cn (base M A)) ` selector (maxfamily out N A C)) =
    gout N A C out selector aggregate"
  unfolding gout_def
  by (rule arg_cong[where f=aggregate], rule image_cong[OF refl]) (rule correct)

theorem preferred_basis_correct:
  assumes f: "finite N"
  shows "aggregate ((\<lambda>M. Cn (effective_basis through mode M A)) `
      preferred_family R (effective_output through mode) N A C) =
    preferred_output R aggregate (effective_output through mode) N A C"
proof -
  have point: "Cn (effective_basis through mode M A) = effective_output through mode M A"
    if "M \<in> preferred_family R (effective_output through mode) N A C" for M
  proof -
    have mn: "M \<subseteq> N"
      using that by (auto simp: preferred_family_def maxfamily_def maximals_def)
    have fm: "finite M" by (rule finite_subset[OF mn f])
    show ?thesis by (rule effective_basis_correct[OF fm])
  qed
  show ?thesis unfolding preferred_output_def
    by (rule arg_cong[where f=aggregate], rule image_cong[OF refl]) (rule point)
qed

section \<open>Generic list selection and a concrete preference\<close>

definition exec_prefer where
  "exec_prefer better F = filter (\<lambda>M. \<not> list_ex
    (\<lambda>K. better K M \<and> \<not> better M K) F) F"
lemma preferred_image:
  "f ` {x\<in>X. \<not> (\<exists>y\<in>X. R (f y) (f x) \<and> \<not> R (f x) (f y))} =
    preferred_sets R (f ` X)"
  by (force simp: preferred_sets_def image_iff)

definition favor_norm where
  "favor_norm n M K \<longleftrightarrow> (n \<in> K \<longrightarrow> n \<in> M)"
lemma favor_norm_preorder: "reflp (favor_norm n) \<and> transp (favor_norm n)"
  by (auto simp: favor_norm_def reflp_def transp_def)

end
