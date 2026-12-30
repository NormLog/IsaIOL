theory IO_Source_Semantics
  imports IO_Preferred
begin

section \<open>Norm identifiers and payload semantics\<close>

text \<open>The set N contains source identifiers. The map encode assigns each
identifier a norm, its payload. Several identifiers can have the same
payload. Output uses the set of payloads, while maximality and preference
compare sets of identifiers. For a payload set S, norm_fiber encode N S
recovers every identifier in N whose payload belongs to S.\<close>

definition identified_output where
  "identified_output out encode I A = out (encode ` I) A"
definition norm_fiber where
  "norm_fiber encode N S = {i\<in>N. encode i \<in> S}"

lemma norm_fiber_subset: "norm_fiber encode N S \<subseteq> N"
  by (auto simp: norm_fiber_def)
lemma norm_fiber_image:
  "S \<subseteq> encode ` N \<Longrightarrow> encode ` norm_fiber encode N S = S"
  by (force simp: norm_fiber_def image_iff)
lemma norm_fiber_extensive:
  "M \<subseteq> N \<Longrightarrow> M \<subseteq> norm_fiber encode N (encode ` M)"
  by (auto simp: norm_fiber_def)

lemma maxfamily_member_iff:
  "M \<in> maxfamily out N A C \<longleftrightarrow>
    M \<subseteq> N \<and> sat (out M A \<union> C) \<and>
    (\<forall>K. K \<subseteq> N \<longrightarrow> sat (out K A \<union> C) \<longrightarrow> M \<subseteq> K \<longrightarrow> M = K)"
  by (auto simp: maxfamily_def maximals_def psubset_eq)

lemma identified_maxfamily_fiber_closed:
  assumes m: "M \<in> maxfamily (identified_output out encode) N A C"
  shows "norm_fiber encode N (encode ` M) = M"
proof -
  have mn: "M \<subseteq> N" and good: "sat (identified_output out encode M A \<union> C)"
    and maximal: "\<And>K. K \<subseteq> N \<Longrightarrow> sat (identified_output out encode K A \<union> C) \<Longrightarrow> M \<subseteq> K \<Longrightarrow> M = K"
    using m by (auto simp: maxfamily_member_iff)
  have im: "encode ` norm_fiber encode N (encode ` M) = encode ` M"
    by (rule norm_fiber_image[OF image_mono[OF mn]])
  have gf: "sat (identified_output out encode (norm_fiber encode N (encode ` M)) A \<union> C)"
    using good by (simp add: identified_output_def im)
  show ?thesis by (rule sym, rule maximal[OF norm_fiber_subset gf norm_fiber_extensive[OF mn]])
qed

lemma identified_maxfamily_image_member:
  assumes m: "M \<in> maxfamily (identified_output out encode) N A C"
  shows "encode ` M \<in> maxfamily out (encode ` N) A C"
proof -
  have mn: "M \<subseteq> N" and good: "sat (out (encode ` M) A \<union> C)"
    and maximal: "\<And>K. K \<subseteq> N \<Longrightarrow> sat (identified_output out encode K A \<union> C) \<Longrightarrow> M \<subseteq> K \<Longrightarrow> M = K"
    using m by (auto simp: maxfamily_member_iff identified_output_def)
  have sub: "encode ` M \<subseteq> encode ` N" by (rule image_mono[OF mn])
  have best: "encode ` M = S" if sn: "S \<subseteq> encode ` N"
    and gs: "sat (out S A \<union> C)" and ms: "encode ` M \<subseteq> S" for S
  proof -
    have im: "encode ` norm_fiber encode N S = S" by (rule norm_fiber_image[OF sn])
    have gf: "sat (identified_output out encode (norm_fiber encode N S) A \<union> C)"
      using gs by (simp add: identified_output_def im)
    have mf: "M \<subseteq> norm_fiber encode N S" using mn ms by (auto simp: norm_fiber_def)
    have eq: "M = norm_fiber encode N S" by (rule maximal[OF norm_fiber_subset gf mf])
    show ?thesis using eq im by simp
  qed
  show ?thesis using sub good best by (auto simp only: maxfamily_member_iff)
qed

lemma identified_maxfamily_fiber_member:
  assumes s: "S \<in> maxfamily out (encode ` N) A C"
  shows "norm_fiber encode N S \<in> maxfamily (identified_output out encode) N A C"
proof -
  have sn: "S \<subseteq> encode ` N" and good: "sat (out S A \<union> C)"
    and maximal: "\<And>K. K \<subseteq> encode ` N \<Longrightarrow> sat (out K A \<union> C) \<Longrightarrow> S \<subseteq> K \<Longrightarrow> S = K"
    using s by (auto simp: maxfamily_member_iff)
  have im: "encode ` norm_fiber encode N S = S" by (rule norm_fiber_image[OF sn])
  have gf: "sat (identified_output out encode (norm_fiber encode N S) A \<union> C)"
    using good by (simp add: identified_output_def im)
  have best: "norm_fiber encode N S = K"
    if kn: "K \<subseteq> N" and gk: "sat (identified_output out encode K A \<union> C)"
      and fk: "norm_fiber encode N S \<subseteq> K" for K
  proof -
    have sk: "S \<subseteq> encode ` K" using image_mono[OF fk, where f=encode] im by simp
    have ki: "encode ` K \<subseteq> encode ` N" by (rule image_mono[OF kn])
    have gki: "sat (out (encode ` K) A \<union> C)" using gk by (simp only: identified_output_def)
    have eq: "S = encode ` K" by (rule maximal[OF ki gki sk])
    have "K \<subseteq> norm_fiber encode N S" using kn eq by (auto simp: norm_fiber_def)
    thus ?thesis by (rule subset_antisym[OF fk])
  qed
  have fn: "norm_fiber encode N S \<subseteq> N" by (rule norm_fiber_subset)
  show ?thesis using fn gf best by (auto simp only: maxfamily_member_iff)
qed

theorem identified_maxfamily_image:
  "(\<lambda>M. encode ` M) ` maxfamily (identified_output out encode) N A C =
    maxfamily out (encode ` N) A C"
proof (rule set_eqI, rule iffI)
  fix S assume "S \<in> (\<lambda>M. encode ` M) ` maxfamily (identified_output out encode) N A C"
  then obtain M where m: "M \<in> maxfamily (identified_output out encode) N A C" "S = encode ` M"
    by blast
  have "encode ` M \<in> maxfamily out (encode ` N) A C"
    by (rule identified_maxfamily_image_member[OF m(1)])
  thus "S \<in> maxfamily out (encode ` N) A C" using m(2) by simp
next
  fix S assume s: "S \<in> maxfamily out (encode ` N) A C"
  have im: "encode ` norm_fiber encode N S = S"
    by (rule norm_fiber_image) (use s in \<open>auto simp: maxfamily_member_iff\<close>)
  have mem: "norm_fiber encode N S \<in> maxfamily (identified_output out encode) N A C"
    by (rule identified_maxfamily_fiber_member[OF s])
  have "encode ` norm_fiber encode N S \<in>
      (\<lambda>M. encode ` M) ` maxfamily (identified_output out encode) N A C"
    by (rule imageI[OF mem])
  thus "S \<in> (\<lambda>M. encode ` M) ` maxfamily (identified_output out encode) N A C"
    by (simp only: im)
qed

section \<open>Conservative ordinary output and identity-sensitive preference\<close>

theorem identified_ordinary_credulous:
  "credulous (identified_output out encode) (maxfamily (identified_output out encode) N A C) A =
    credulous out (maxfamily out (encode ` N) A C) A"
  unfolding credulous_def
  by (simp add: identified_output_def setcompr_eq_image identified_maxfamily_image[symmetric] image_image)
theorem identified_ordinary_skeptical:
  "skeptical (identified_output out encode) (maxfamily (identified_output out encode) N A C) A =
    skeptical out (maxfamily out (encode ` N) A C) A"
  unfolding skeptical_def
  by (simp add: identified_output_def setcompr_eq_image identified_maxfamily_image[symmetric] image_image)

lemma preferred_inverse_image:
  assumes inv: "\<And>M. M \<in> F \<Longrightarrow> back (f M) = M"
  shows "f ` preferred_sets R F = preferred_sets (\<lambda>S T. R (back S) (back T)) (f ` F)"
proof -
  have sel: "preferred_sets R F =
    {M\<in>F. \<not> (\<exists>K\<in>F. R (back (f K)) (back (f M)) \<and> \<not> R (back (f M)) (back (f K)))}"
    by (auto simp: preferred_sets_def inv)
  show ?thesis unfolding sel by (rule preferred_image)
qed

theorem identified_preferred_family_image:
  "(\<lambda>M. encode ` M) ` preferred_family R (identified_output out encode) N A C =
    preferred_family (\<lambda>S T. R (norm_fiber encode N S) (norm_fiber encode N T)) out (encode ` N) A C"
proof -
  have inv: "\<And>M. M \<in> maxfamily (identified_output out encode) N A C \<Longrightarrow>
      norm_fiber encode N (encode ` M) = M"
    by (rule identified_maxfamily_fiber_closed)
  have h: "(\<lambda>M. encode ` M) ` preferred_sets R (maxfamily (identified_output out encode) N A C) =
    preferred_sets (\<lambda>S T. R (norm_fiber encode N S) (norm_fiber encode N T))
      ((\<lambda>M. encode ` M) ` maxfamily (identified_output out encode) N A C)"
    by (rule preferred_inverse_image) (rule inv)
  show ?thesis using h by (simp only: preferred_family_selector identified_maxfamily_image)
qed

theorem identified_preferred_output_transport:
  "preferred_output R aggregate (identified_output out encode) N A C =
    preferred_output (\<lambda>S T. R (norm_fiber encode N S) (norm_fiber encode N T)) aggregate out (encode ` N) A C"
  unfolding preferred_output_def
  by (simp add: identified_output_def identified_preferred_family_image[symmetric] image_image)

text \<open>A maximal feasible alternative contains all identifiers in N for
each of its payloads. Recovering those identifiers therefore preserves
every comparison on maximal alternatives. For arbitrary subsets this can
fail. Two singleton sets with the same payload can differ on whether they
contain a favored identifier.\<close>

theorem identity_preference_not_quotient:
  assumes ij: "i \<noteq> j" and same: "encode i = encode j"
  shows "\<not> (\<exists>R. \<forall>M K. favor_norm i M K = R (encode ` M) (encode ` K))"
proof
  assume "\<exists>R. \<forall>M K. favor_norm i M K = R (encode ` M) (encode ` K)"
  then obtain R where r: "\<And>M K. favor_norm i M K = R (encode ` M) (encode ` K)" by blast
  have yes: "R (encode ` {i}) (encode ` {j})" using r[of "{i}" "{j}"] ij by (simp add: favor_norm_def)
  have no: "\<not> R (encode ` {j}) (encode ` {i})" using r[of "{j}" "{i}"] ij by (simp add: favor_norm_def)
  show False using yes no same by simp
qed

end
