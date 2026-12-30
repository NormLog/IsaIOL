theory IO_Certified
  imports IO_Constrained
begin

datatype io_mode = Simple | Basic | Reusable | Basic_Reusable

fun basis where
  "basis Simple = B1"
| "basis Basic = B2"
| "basis Reusable = B3"
| "basis Basic_Reusable = B4"
fun io_output where
  "io_output Simple = out1"
| "io_output Basic = out2"
| "io_output Reusable = out3"
| "io_output Basic_Reusable = out4"

theorem basis_correct:
  "finite N \<Longrightarrow> Cn (basis mode N A) = io_output mode N A"
  by (cases mode) (simp_all add: B1_correct B2_correct B3_correct B4_correct)
theorem basis_finite:
  "finite N \<Longrightarrow> finite (basis mode N A)"
  by (cases mode) (simp_all add: finite_B1 finite_B2 finite_B3 finite_B4)

fun throughput_basis where
  "throughput_basis Simple N A = A \<union> B1 N A"
| "throughput_basis Basic N A = A \<union> material N"
| "throughput_basis Reusable N A = A \<union> B3 N A"
| "throughput_basis Basic_Reusable N A = A \<union> material N"

definition effective_basis where
  "effective_basis through mode N A =
    (if through then throughput_basis mode N A else basis mode N A)"
definition effective_output where
  "effective_output through mode N A =
    io_output mode (if through then N \<union> identity_norms else N) A"

theorem effective_basis_correct:
  assumes "finite N"
  shows "Cn (effective_basis through mode N A) = effective_output through mode N A"
  using assms by (cases through; cases mode)
    (simp_all add: effective_basis_def effective_output_def B1_correct B2_correct
      B3_correct B4_correct throughput1_correct throughput2_reduction
      throughput3_reduction throughput4_reduction)
theorem effective_basis_finite:
  "finite N \<Longrightarrow> finite A \<Longrightarrow> finite (effective_basis through mode N A)"
  by (cases through; cases mode)
    (simp_all add: effective_basis_def finite_B1 finite_B2 finite_B3 finite_B4 material_def)

locale sat_oracle =
  fixes solve :: "'w form set \<Rightarrow> bool"
  assumes solve_correct: "\<And>F. solve F = sat F"
begin

definition directly_triggered where
  "directly_triggered N A = {n\<in>N. \<not> solve (A \<union> {-fst n})}"
definition weakly_triggered where
  "weakly_triggered A S \<longleftrightarrow> S \<noteq> {} \<and>
    \<not> solve (A \<union> ((\<lambda>n. -fst n) ` S))"
lemma direct_oracle_correct: "directly_triggered N A = triggered N A"
  by (simp add: directly_triggered_def triggered_def solve_correct entailment_SAT)
lemma weak_oracle_correct: "weakly_triggered A S = weak A S"
  by (simp add: weakly_triggered_def solve_correct weak_SAT)

definition oracle_B1 where
  "oracle_B1 N A = heads (directly_triggered N A)"
definition oracle_B2 where
  "oracle_B2 N A = {\<Union>(snd ` S) |S. S \<subseteq> N \<and> weakly_triggered A S}"
definition oracle_B3 where
  "oracle_B3 N A = heads (the (while_option
    (\<lambda>S. directly_triggered N (A \<union> heads S) \<noteq> S)
    (\<lambda>S. directly_triggered N (A \<union> heads S)) {}))"
theorem oracle_reusable_terminates:
  "finite N \<Longrightarrow> \<exists>S. while_option
    (\<lambda>S. directly_triggered N (A \<union> heads S) \<noteq> S)
    (\<lambda>S. directly_triggered N (A \<union> heads S)) {} = Some S"
  using run3_terminates[of N A]
  by (simp add: direct_oracle_correct run3_def step_def[abs_def])

fun oracle_basis where
  "oracle_basis Simple N A = oracle_B1 N A"
| "oracle_basis Basic N A = oracle_B2 N A"
| "oracle_basis Reusable N A = oracle_B3 N A"
| "oracle_basis Basic_Reusable N A = oracle_B2 N (A \<union> material N)"
lemma oracle_basis_eq:
  "oracle_basis mode N A = basis mode N A"
  by (cases mode)
    (simp_all add: oracle_B1_def oracle_B2_def oracle_B3_def direct_oracle_correct
      weak_oracle_correct B1_def B2_def B3_def B4_def run3_def step_def[abs_def])

definition compute_basis where
  "compute_basis through mode N A = (if through then
    (case mode of Simple \<Rightarrow> A \<union> oracle_basis Simple N A
      | Reusable \<Rightarrow> A \<union> oracle_basis Reusable N A
      | _ \<Rightarrow> A \<union> material N)
    else oracle_basis mode N A)"
lemma compute_basis_eq:
  "compute_basis through mode N A = effective_basis through mode N A"
  by (cases mode) (simp_all add: compute_basis_def effective_basis_def oracle_basis_eq)

definition compute_family where
  "compute_family through mode N A C = select (\<lambda>M. solve (compute_basis through mode M A \<union> C)) N"

theorem compute_family_correct:
  assumes f: "finite N"
  shows "compute_family through mode N A C = maxfamily (effective_output through mode) N A C"
  unfolding compute_family_def solve_correct compute_basis_eq
proof (rule constrained_selection_correct[OF f])
  fix M assume mn: "M \<subseteq> N"
  have fm: "finite M" by (rule finite_subset[OF mn f])
  show "Cn (effective_basis through mode M A) = effective_output through mode M A"
    by (rule effective_basis_correct[OF fm])
qed

definition decide where
  "decide through mode N A p \<longleftrightarrow> \<not> solve (compute_basis through mode N A \<union> {-p})"
theorem decide_correct:
  assumes f: "finite N"
  shows "decide through mode N A p \<longleftrightarrow> p \<in> effective_output through mode N A"
  by (simp only: decide_def compute_basis_eq solve_correct entailment_SAT[symmetric]
    effective_basis_correct[OF f])

definition decide_credulous where
  "decide_credulous through mode N A C p \<longleftrightarrow>
    (\<exists>M\<in>compute_family through mode N A C. decide through mode M A p)"
definition decide_skeptical where
  "decide_skeptical through mode N A C p \<longleftrightarrow>
    (\<forall>M\<in>compute_family through mode N A C. decide through mode M A p)"

lemma family_subset:
  "M \<in> maxfamily out N A C \<Longrightarrow> M \<subseteq> N"
  by (auto simp: maxfamily_def maximals_def)

theorem decide_credulous_correct:
  assumes f: "finite N"
  shows "decide_credulous through mode N A C p \<longleftrightarrow>
    p \<in> credulous (effective_output through mode) (maxfamily (effective_output through mode) N A C) A"
proof -
  let ?F = "maxfamily (effective_output through mode) N A C"
  have point: "decide through mode M A p \<longleftrightarrow> p \<in> effective_output through mode M A"
    if "M \<in> ?F" for M
    by (rule decide_correct) (rule finite_subset[OF family_subset[OF that] f])
  show ?thesis unfolding decide_credulous_def compute_family_correct[OF f] credulous_def
    using point by blast
qed

theorem decide_skeptical_correct:
  assumes f: "finite N"
  shows "decide_skeptical through mode N A C p \<longleftrightarrow>
    p \<in> skeptical (effective_output through mode) (maxfamily (effective_output through mode) N A C) A"
proof -
  let ?F = "maxfamily (effective_output through mode) N A C"
  have point: "decide through mode M A p \<longleftrightarrow> p \<in> effective_output through mode M A"
    if "M \<in> ?F" for M
    by (rule decide_correct) (rule finite_subset[OF family_subset[OF that] f])
  show ?thesis unfolding decide_skeptical_def compute_family_correct[OF f] skeptical_def
    using point by blast
qed

end

end
