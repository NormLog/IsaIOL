theory IO_SAT_Refinement
  imports IO_Norm_Identities IO_CNF
begin

section \<open>Executable reasoning with an explicit SAT backend\<close>

text \<open>The reasoning procedures take a SAT function query as a parameter.
The locale formula_sat_backend requires query to return True exactly when
the formulas in its argument list have a common model. This contract lets
the refinement proofs replace each query by the reference truth-table
procedure prop_sat.\<close>

definition be_entails where "be_entails query A p = (\<not> query (Neg p # A))"
definition be_trigger where "be_trigger query N A = filter (\<lambda>n. be_entails query A (fst n)) N"
definition be_B1 where "be_B1 query N A = map snd (be_trigger query N A)"
definition be_equiv where "be_equiv query p q = (be_entails query [p] q \<and> be_entails query [q] p)"
definition be_norm_equiv where
  "be_norm_equiv query n m = (be_equiv query (fst n) (fst m) \<and> be_equiv query (snd n) (snd m))"
definition be_same where
  "be_same query N M = (list_all (\<lambda>n. list_ex (be_norm_equiv query n) M) N \<and>
    list_all (\<lambda>m. list_ex (be_norm_equiv query m) N) M)"
definition be_step where "be_step query N A S = be_trigger query N (A @ map snd S)"
definition be_run3 where
  "be_run3 query N A = while_option (\<lambda>S. \<not> be_same query (be_step query N A S) S)
    (be_step query N A) []"
definition be_B3 where "be_B3 query N A = map snd (the (be_run3 query N A))"
definition be_mus_test where
  "be_mus_test query C = (\<not> query (map item_formula C) \<and>
    list_all (\<lambda>c. query (map item_formula (filter (\<lambda>d. d \<noteq> c) C))) C)"
definition be_muses where "be_muses query D = filter (be_mus_test query) (sublists D)"
definition be_B2 where
  "be_B2 query N A = (if query A then
    map (\<lambda>C. disjunction (map snd (support_list C))) (be_muses query (mus_query A N)) else map snd N)"
fun be_basis where
  "be_basis query Simple N A = be_B1 query N A"
| "be_basis query Basic N A = be_B2 query N A"
| "be_basis query Reusable N A = be_B3 query N A"
| "be_basis query Basic_Reusable N A = be_B2 query N (A @ exec_material N)"
fun be_throughput where
  "be_throughput query Simple N A = A @ be_B1 query N A"
| "be_throughput query Basic N A = A @ exec_material N"
| "be_throughput query Reusable N A = A @ be_B3 query N A"
| "be_throughput query Basic_Reusable N A = A @ exec_material N"
definition be_effective_basis where
  "be_effective_basis query through mode N A =
    (if through then be_throughput query mode N A else be_basis query mode N A)"
definition be_decide where
  "be_decide query through mode N A p = be_entails query (be_effective_basis query through mode N A) p"
definition be_consistent where
  "be_consistent query through mode A C N = query (be_effective_basis query through mode N A @ C)"
definition be_id_family where
  "be_id_family query code through mode N A C = exec_prefer (\<lambda>M K. id_subset K M)
    (filter (\<lambda>L. be_consistent query through mode A C (map code L)) (sublists N))"
definition be_id_preferred_family where
  "be_id_preferred_family query better code through mode N A C =
    exec_prefer better (be_id_family query code through mode N A C)"
definition be_id_credulous where
  "be_id_credulous query better code through mode N A C p = list_ex
    (\<lambda>M. be_decide query through mode (map code M) A p)
    (be_id_preferred_family query better code through mode N A C)"
definition be_id_skeptical where
  "be_id_skeptical query better code through mode N A C p = list_all
    (\<lambda>M. be_decide query through mode (map code M) A p)
    (be_id_preferred_family query better code through mode N A C)"

section \<open>Parametric correctness and refinement\<close>

locale formula_sat_backend =
  fixes query :: "'a pformula list \<Rightarrow> bool"
  assumes query_correct: "\<And>ps. query ps = satisfiable (set ps)"
begin
lemma query_refines: "query ps = prop_sat ps"
  by (simp only: query_correct prop_sat_correct)
lemma be_entails_refines: "be_entails query A p = exec_entails A p"
  by (simp add: be_entails_def exec_entails_def query_refines)
lemma be_trigger_refines: "be_trigger query N A = exec_trigger N A"
  by (simp add: be_trigger_def exec_trigger_def be_entails_refines)
lemma be_B1_refines: "be_B1 query N A = exec_B1 N A"
  by (simp add: be_B1_def exec_B1_def be_trigger_refines)
lemma be_equiv_refines: "be_equiv query p q = exec_equiv p q"
  by (simp add: be_equiv_def exec_equiv_def be_entails_refines)
lemma be_norm_equiv_refines: "be_norm_equiv query n m = exec_norm_equiv n m"
  by (simp add: be_norm_equiv_def exec_norm_equiv_def be_equiv_refines)
lemma be_same_refines: "be_same query N M = exec_same_norms N M"
proof -
  have eq: "be_norm_equiv query = exec_norm_equiv"
    by (rule ext)+ (rule be_norm_equiv_refines)
  show ?thesis by (simp add: be_same_def exec_same_norms_def eq)
qed
lemma be_step_refines: "be_step query N A S = exec_step N A S"
  by (simp add: be_step_def exec_step_def be_trigger_refines)
lemma be_run3_refines: "be_run3 query N A = exec_run3 N A"
proof -
  have eq: "be_step query N A = exec_step N A"
    by (rule ext) (rule be_step_refines)
  show ?thesis by (simp add: be_run3_def exec_run3_def be_same_refines eq)
qed
lemma be_B3_refines: "be_B3 query N A = exec_B3 N A"
  by (simp add: be_B3_def exec_B3_def be_run3_refines)
lemma be_mus_test_refines: "be_mus_test query C = exec_mus_test C"
  by (simp add: be_mus_test_def exec_mus_test_def query_refines)
lemma be_muses_refines: "be_muses query D = exec_muses D"
proof -
  have eq: "be_mus_test query = exec_mus_test"
    by (rule ext) (rule be_mus_test_refines)
  show ?thesis by (simp add: be_muses_def exec_muses_def eq)
qed
lemma be_B2_refines: "be_B2 query N A = exec_MUS_B2 N A"
  by (simp add: be_B2_def exec_MUS_B2_def mus_B2_with_def be_muses_refines query_refines)
lemma be_basis_refines: "be_basis query mode N A = mus_basis mode N A"
  by (cases mode) (simp_all add: be_B1_refines be_B2_refines be_B3_refines)
lemma be_effective_basis_refines:
  "be_effective_basis query through mode N A = mus_effective_basis through mode N A"
  by (cases through; cases mode)
     (simp_all add: be_effective_basis_def mus_effective_basis_def exec_effective_basis_def
       be_B1_refines be_B2_refines be_B3_refines)
theorem be_decide_correct:
  "be_decide query through mode N A p \<longleftrightarrow>
    denote p \<in> effective_output through mode (translate_norms (set N)) (translate (set A))"
  by (simp only: be_decide_def be_entails_refines be_effective_basis_refines
      mus_decide_def[symmetric] mus_decide_correct)
lemma be_consistent_refines:
  "be_consistent query through mode A C N = mus_consistent through mode A C N"
  by (simp add: be_consistent_def mus_consistent_def be_effective_basis_refines query_refines)
lemma be_id_family_refines:
  "be_id_family query code through mode N A C = id_family code through mode N A C"
proof -
  have eq: "(\<lambda>L. be_consistent query through mode A C (map code L)) =
      id_consistent code through mode A C"
    by (rule ext) (simp add: id_consistent_def be_consistent_refines)
  show ?thesis by (simp only: be_id_family_def id_family_def eq)
qed
theorem be_id_family_correct:
  "set ` set (be_id_family query code through mode N A C) =
    maxfamily (id_output code through mode) (set N) (translate (set A)) (translate (set C))"
  by (simp only: be_id_family_refines id_family_correct)
lemma be_id_preferred_family_refines:
  "be_id_preferred_family query better code through mode N A C =
    id_preferred_family better code through mode N A C"
  by (simp add: be_id_preferred_family_def id_preferred_family_def be_id_family_refines)
theorem be_id_skeptical_correct:
  assumes bridge: "\<And>M K. better M K = R (set M) (set K)"
  shows "be_id_skeptical query better code through mode N A C p \<longleftrightarrow>
    denote p \<in> preferred_skeptical R (id_output code through mode)
      (set N) (translate (set A)) (translate (set C))"
proof -
  have eq: "be_id_skeptical query better code through mode N A C p =
    id_preferred_skeptical better code through mode N A C p"
    by (simp add: be_id_skeptical_def id_preferred_skeptical_def be_id_preferred_family_refines
      id_decide_def be_decide_def be_entails_refines be_effective_basis_refines mus_decide_def)
  show ?thesis unfolding eq by (rule id_preferred_skeptical_correct) (rule bridge)
qed
theorem be_id_credulous_correct:
  assumes bridge: "\<And>M K. better M K = R (set M) (set K)"
  shows "be_id_credulous query better code through mode N A C p \<longleftrightarrow>
    denote p \<in> preferred_credulous R (id_output code through mode)
      (set N) (translate (set A)) (translate (set C))"
proof -
  have eq: "be_id_credulous query better code through mode N A C p =
    id_preferred_credulous better code through mode N A C p"
    by (simp add: be_id_credulous_def id_preferred_credulous_def be_id_preferred_family_refines
      id_decide_def be_decide_def be_entails_refines be_effective_basis_refines mus_decide_def)
  show ?thesis unfolding eq by (rule id_preferred_credulous_correct) (rule bridge)
qed
end

sublocale partial_cnf_backend < formulas: formula_sat_backend backend_sat
  by standard (rule backend_sat_correct)

section \<open>Search payloads, recover source IDs, and prepare bases for repeated queries\<close>

definition be_fiber_family where
  "be_fiber_family query code through mode N A C =
    map (\<lambda>P. filter (\<lambda>i. List.member P (code i)) N)
      (be_id_family query id through mode (remdups (map code N)) A C)"

lemma id_output_payload:
  "identified_output (id_output id through mode) code = id_output code through mode"
  by (rule ext)+ (simp add: identified_output_def id_output_def)

theorem (in formula_sat_backend) be_fiber_family_correct:
  "set ` set (be_fiber_family query code through mode N A C) =
    maxfamily (id_output code through mode) (set N) (translate (set A)) (translate (set C))"
proof -
  let ?out = "id_output id through mode"
  let ?F = "maxfamily ?out (code ` set N) (translate (set A)) (translate (set C))"
  let ?G = "maxfamily (identified_output ?out code) (set N) (translate (set A)) (translate (set C))"
  have projection: "set ` set (be_id_family query id through mode (remdups (map code N)) A C) = ?F"
    by (simp add: be_id_family_correct)
  have "set ` set (be_fiber_family query code through mode N A C) = norm_fiber code (set N) ` ?F"
    unfolding be_fiber_family_def projection[symmetric] by (simp add: image_image norm_fiber_def)
  also have "... = ?G"
  proof (rule set_eqI, rule iffI)
    fix M assume "M \<in> norm_fiber code (set N) ` ?F"
    then obtain S where member: "S \<in> ?F" and M: "M = norm_fiber code (set N) S" by (elim imageE)
    show "M \<in> ?G" unfolding M by (rule identified_maxfamily_fiber_member[OF member])
  next
    fix M assume m: "M \<in> ?G"
    have "code ` M \<in> ?F" by (rule identified_maxfamily_image_member[OF m])
    moreover have "norm_fiber code (set N) (code ` M) = M" by (rule identified_maxfamily_fiber_closed[OF m])
    ultimately show "M \<in> norm_fiber code (set N) ` ?F" by (metis imageI)
  qed
  finally show ?thesis by (simp only: id_output_payload)
qed

definition be_selected_ids where
  "be_selected_ids query better code through mode N A C =
    exec_prefer better (be_fiber_family query code through mode N A C)"

theorem (in formula_sat_backend) be_selected_ids_correct:
  assumes bridge: "\<And>M K. better M K = R (set M) (set K)"
  shows "set ` set (be_selected_ids query better code through mode N A C) =
    preferred_family R (id_output code through mode) (set N) (translate (set A)) (translate (set C))"
  by (simp only: be_selected_ids_def id_prefer_refines[where better=better and R=R, OF bridge] be_fiber_family_correct preferred_family_selector)

definition be_prepare_alternatives where
  "be_prepare_alternatives query code through mode A F =
    map (\<lambda>M. be_effective_basis query through mode (remdups (map code M)) A) F"

definition be_answer where
  "be_answer query some bases p =
    (if some then list_ex (\<lambda>B. be_entails query B p) bases else list_all (\<lambda>B. be_entails query B p) bases)"

lemma (in formula_sat_backend) prepared_ordinary_correct:
  "be_answer query False [be_effective_basis query through mode N A] p =
   be_decide query through mode N A p"
  by (simp add: be_answer_def be_decide_def)

theorem (in formula_sat_backend) prepared_preferred_correct:
  assumes bridge: "\<And>M K. better M K = R (set M) (set K)"
  shows "be_answer query some (be_prepare_alternatives query code through mode A
    (be_selected_ids query better code through mode N A C)) p =
    (if some then be_id_credulous query better code through mode N A C p
     else be_id_skeptical query better code through mode N A C p)"
proof -
  let ?F = "be_selected_ids query better code through mode N A C"
  have eq: "set ` set ?F = set ` set (be_id_preferred_family query better code through mode N A C)"
    by (simp only: be_selected_ids_correct[where better=better and R=R, OF bridge]
       be_id_preferred_family_refines id_preferred_family_correct[where better=better and R=R, OF bridge])
  have decide: "be_entails query (be_effective_basis query through mode (remdups (map code M)) A) p =
    (denote p \<in> id_output code through mode (set M) (translate (set A)))" for M
    by (simp only: be_decide_def[symmetric] be_decide_correct id_output_def set_remdups set_map)
  let ?P = "\<lambda>S. denote p \<in> id_output code through mode S (translate (set A))"
  have old: "be_decide query through mode (map code M) A p = ?P (set M)" for M
    by (simp only: be_decide_correct id_output_def set_map)
  let ?L = "be_id_preferred_family query better code through mode N A C"
  have ex: "(\<exists>S\<in>set ` set ?F. ?P S) = (\<exists>S\<in>set ` set ?L. ?P S)"
    by (simp only: eq)
  have all: "(\<forall>S\<in>set ` set ?F. ?P S) = (\<forall>S\<in>set ` set ?L. ?P S)"
    by (simp only: eq)
  show ?thesis using ex all
    by (cases some; simp add: be_answer_def be_prepare_alternatives_def be_id_credulous_def
         be_id_skeptical_def list_all_iff list_ex_iff decide old)

qed

end
