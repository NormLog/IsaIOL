theory IO_Norm_Identities
  imports IO_Source_Semantics IO_MUS
begin

section \<open>Executable selection over source identifiers\<close>

text \<open>The search enumerates sublists of source identifiers. The function
code assigns each identifier a payload, a pair of body and head formulas.
Output and consistency tests use these pairs. Maximality and preference
comparisons use sets of identifiers, so distinct sources remain distinguishable
even when their formulas coincide.\<close>

definition id_output where
  "id_output code through mode I A =
    effective_output through mode (translate_norms (code ` I)) A"
lemma id_output_identified:
  "id_output code through mode =
    identified_output (effective_output through mode) (norm_denotation \<circ> code)"
  by (rule ext)+ (simp add: id_output_def identified_output_def translate_norms_image image_image)

definition id_consistent where
  "id_consistent code through mode A C L = mus_consistent through mode A C (map code L)"
lemma id_consistent_correct:
  "id_consistent code through mode A C L \<longleftrightarrow>
    sat (id_output code through mode (set L) (translate (set A)) \<union> translate (set C))"
  by (simp add: id_consistent_def mus_consistent_refines exec_consistent_correct id_output_def)

definition id_subset where
  "id_subset M K = list_all (\<lambda>i. List.member K i) M"
lemma id_subset_correct: "id_subset M K \<longleftrightarrow> set M \<subseteq> set K"
  by (auto simp: id_subset_def list_all_iff)

lemma id_prefer_refines:
  assumes bridge: "\<And>M K. better M K = R (set M) (set K)"
  shows "set ` set (exec_prefer better F) = preferred_sets R (set ` set F)"
  unfolding exec_prefer_def set_filter list_ex_iff bridge
  by (rule preferred_image)
lemma preferred_supersets:
  "preferred_sets (\<lambda>M K. K \<subseteq> M) F = maximals F"
  by (auto simp: preferred_sets_def maximals_def psubset_eq)

definition id_family where
  "id_family code through mode N A C =
    exec_prefer (\<lambda>M K. id_subset K M)
      (filter (id_consistent code through mode A C) (sublists N))"

theorem id_family_correct:
  "set ` set (id_family code through mode N A C) =
    maxfamily (id_output code through mode) (set N) (translate (set A)) (translate (set C))"
proof -
  let ?ok = "\<lambda>I. sat (id_output code through mode I (translate (set A)) \<union> translate (set C))"
  have filtered: "set ` set (filter (id_consistent code through mode A C) (sublists N)) =
      {I\<in>set ` set (sublists N). ?ok I}"
    by (auto simp: id_consistent_correct image_iff)
  have candidates: "set ` set (filter (id_consistent code through mode A C) (sublists N)) =
      {I. I \<subseteq> set N \<and> ?ok I}"
    by (simp only: filtered sublists_sets Pow_iff)
  have sel: "set ` set (id_family code through mode N A C) =
    preferred_sets (\<lambda>M K. K \<subseteq> M)
      (set ` set (filter (id_consistent code through mode A C) (sublists N)))"
    unfolding id_family_def by (rule id_prefer_refines) (simp add: id_subset_correct)
  show ?thesis by (simp only: sel candidates preferred_supersets maxfamily_def)
qed

definition id_decide where
  "id_decide code through mode L A p = mus_decide through mode (map code L) A p"
lemma id_decide_correct:
  "id_decide code through mode L A p \<longleftrightarrow>
    denote p \<in> id_output code through mode (set L) (translate (set A))"
  by (simp add: id_decide_def mus_decide_correct id_output_def)

definition id_preferred_family where
  "id_preferred_family better code through mode N A C =
    exec_prefer better (id_family code through mode N A C)"
theorem id_preferred_family_correct:
  assumes bridge: "\<And>M K. better M K = R (set M) (set K)"
  shows "set ` set (id_preferred_family better code through mode N A C) =
    preferred_family R (id_output code through mode) (set N) (translate (set A)) (translate (set C))"
proof -
  have sel: "set ` set (id_preferred_family better code through mode N A C) =
    preferred_sets R (set ` set (id_family code through mode N A C))"
    unfolding id_preferred_family_def by (rule id_prefer_refines) (rule bridge)
  show ?thesis by (simp only: sel id_family_correct preferred_family_selector)
qed

definition id_preferred_credulous where
  "id_preferred_credulous better code through mode N A C p = list_ex
    (\<lambda>M. id_decide code through mode M A p) (id_preferred_family better code through mode N A C)"
definition id_preferred_skeptical where
  "id_preferred_skeptical better code through mode N A C p = list_all
    (\<lambda>M. id_decide code through mode M A p) (id_preferred_family better code through mode N A C)"

theorem id_preferred_credulous_correct:
  assumes bridge: "\<And>M K. better M K = R (set M) (set K)"
  shows "id_preferred_credulous better code through mode N A C p \<longleftrightarrow>
    denote p \<in> preferred_credulous R (id_output code through mode)
      (set N) (translate (set A)) (translate (set C))"
proof -
  have fam: "set ` set (id_preferred_family better code through mode N A C) =
    preferred_family R (id_output code through mode) (set N) (translate (set A)) (translate (set C))"
    by (rule id_preferred_family_correct) (rule bridge)
  have "id_preferred_credulous better code through mode N A C p \<longleftrightarrow>
    denote p \<in> credulous (id_output code through mode)
      (set ` set (id_preferred_family better code through mode N A C)) (translate (set A))"
    by (auto simp: id_preferred_credulous_def list_ex_iff id_decide_correct credulous_def)
  thus ?thesis by (simp only: fam preferred_credulous_def)
qed

theorem id_preferred_skeptical_correct:
  assumes bridge: "\<And>M K. better M K = R (set M) (set K)"
  shows "id_preferred_skeptical better code through mode N A C p \<longleftrightarrow>
    denote p \<in> preferred_skeptical R (id_output code through mode)
      (set N) (translate (set A)) (translate (set C))"
proof -
  have fam: "set ` set (id_preferred_family better code through mode N A C) =
    preferred_family R (id_output code through mode) (set N) (translate (set A)) (translate (set C))"
    by (rule id_preferred_family_correct) (rule bridge)
  have "id_preferred_skeptical better code through mode N A C p \<longleftrightarrow>
    denote p \<in> skeptical (id_output code through mode)
      (set ` set (id_preferred_family better code through mode N A C)) (translate (set A))"
    by (auto simp: id_preferred_skeptical_def list_all_iff id_decide_correct skeptical_def)
  thus ?thesis by (simp only: fam preferred_skeptical_def)
qed

definition id_favor where
  "id_favor i M K = (List.member K i \<longrightarrow> List.member M i)"
lemma id_favor_correct:
  "id_favor i M K = favor_norm i (set M) (set K)"
  by (simp add: id_favor_def favor_norm_def)

definition identity_demo :: "nat \<Rightarrow> bool pformula \<times> bool pformula" where
  "identity_demo i = (Neg Bottom, if i = 2 then Neg (Atom False) else Atom False)"
lemma identity_regressions:
  "sort_key hd (remdups (map sort (id_family identity_demo False Simple [0,1,2] [] []))) = [[0,1],[2]]"
  "id_preferred_skeptical (id_favor 0) identity_demo False Simple [0,1,2] [] [] (Atom False)"
  "id_preferred_skeptical (id_favor 2) identity_demo False Simple [0,1,2] [] [] (Neg (Atom False))"
  "sort_key hd (remdups (map (sort \<circ> remdups) (id_family identity_demo False Simple [0,0,1,2] [] []))) = [[0,1],[2]]"
  "id_family identity_demo False Simple [0,1,2] [] [Bottom] = []"
  "id_preferred_skeptical (id_favor 0) identity_demo False Simple [0,1,2] [] [Bottom] Bottom"
  by code_simp+

export_code id_family id_decide id_preferred_family id_preferred_credulous
  id_preferred_skeptical id_favor checking SML

end
