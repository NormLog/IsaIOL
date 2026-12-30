theory IO_Backend_Engine
  imports IO_SAT_Refinement IO_String_Interface IO_Tier_Preference
begin

section \<open>Native-string backend entry points\<close>

definition backend_prepare_basis :: "(runtime_formula list \<Rightarrow> bool) \<Rightarrow> bool \<Rightarrow> io_mode \<Rightarrow>
    runtime_norm list \<Rightarrow> runtime_formula list \<Rightarrow> runtime_formula list" where
  "backend_prepare_basis query through mode N A =
    be_effective_basis query through mode (remdups N) A"

definition backend_decide :: "(runtime_formula list \<Rightarrow> bool) \<Rightarrow> bool \<Rightarrow> io_mode \<Rightarrow>
    runtime_norm list \<Rightarrow> runtime_formula list \<Rightarrow> runtime_formula \<Rightarrow> bool" where
  "backend_decide query through mode N A p =
    be_entails query (backend_prepare_basis query through mode N A) p"

theorem backend_prepare_basis_correct:
  assumes "formula_sat_backend query"
  shows "Cn (translate (set (backend_prepare_basis query through mode N A))) =
    effective_output through mode (translate_norms (set N)) (translate (set A))"
  by (simp add: backend_prepare_basis_def formula_sat_backend.be_effective_basis_refines[OF assms]
      mus_effective_basis_correct)

theorem backend_decide_correct:
  assumes "formula_sat_backend query"
  shows "backend_decide query through mode N A p \<longleftrightarrow>
    denote p \<in> effective_output through mode (translate_norms (set N)) (translate (set A))"
  by (simp add: backend_decide_def backend_prepare_basis_def be_decide_def[symmetric]
      formula_sat_backend.be_decide_correct[OF assms])

definition backend_id_family :: "(runtime_formula list \<Rightarrow> bool) \<Rightarrow> runtime_payload \<Rightarrow>
    bool \<Rightarrow> io_mode \<Rightarrow> runtime_ids \<Rightarrow> runtime_formula list \<Rightarrow> runtime_formula list \<Rightarrow> runtime_ids list" where
  "backend_id_family = be_id_family"
definition backend_id_credulous :: "(runtime_formula list \<Rightarrow> bool) \<Rightarrow> runtime_id_comparison \<Rightarrow>
    runtime_payload \<Rightarrow> bool \<Rightarrow> io_mode \<Rightarrow> runtime_ids \<Rightarrow> runtime_formula list \<Rightarrow>
    runtime_formula list \<Rightarrow> runtime_formula \<Rightarrow> bool" where
  "backend_id_credulous = be_id_credulous"
definition backend_id_skeptical :: "(runtime_formula list \<Rightarrow> bool) \<Rightarrow> runtime_id_comparison \<Rightarrow>
    runtime_payload \<Rightarrow> bool \<Rightarrow> io_mode \<Rightarrow> runtime_ids \<Rightarrow> runtime_formula list \<Rightarrow>
    runtime_formula list \<Rightarrow> runtime_formula \<Rightarrow> bool" where
  "backend_id_skeptical = be_id_skeptical"

definition backend_tier_preference :: "runtime_ids list \<Rightarrow> runtime_id_comparison" where
  "backend_tier_preference = exec_tier_preference"

lemma backend_tier_preference_correct:
  "backend_tier_preference ts ms ks = tier_preference ts (set ms) (set ks)"
  by (simp add: backend_tier_preference_def exec_tier_preference_correct)

theorem (in formula_sat_backend) tier_credulous_correct:
  "be_id_credulous query (backend_tier_preference ts) code through mode N A C p \<longleftrightarrow>
    denote p \<in> preferred_credulous (tier_preference ts) (id_output code through mode)
      (set N) (translate (set A)) (translate (set C))"
  by (rule be_id_credulous_correct) (rule backend_tier_preference_correct)

theorem (in formula_sat_backend) tier_skeptical_correct:
  "be_id_skeptical query (backend_tier_preference ts) code through mode N A C p \<longleftrightarrow>
    denote p \<in> preferred_skeptical (tier_preference ts) (id_output code through mode)
      (set N) (translate (set A)) (translate (set C))"
  by (rule be_id_skeptical_correct) (rule backend_tier_preference_correct)

section \<open>Prepared bases and adaptive search on named sources\<close>

definition backend_selected_ids :: "(runtime_formula list \<Rightarrow> bool) \<Rightarrow> runtime_id_comparison \<Rightarrow>
    runtime_payload \<Rightarrow> bool \<Rightarrow> io_mode \<Rightarrow> runtime_ids \<Rightarrow> runtime_formula list \<Rightarrow> runtime_formula list \<Rightarrow> runtime_ids list" where
  "backend_selected_ids = be_selected_ids"

definition backend_direct_selected_ids :: "(runtime_formula list \<Rightarrow> bool) \<Rightarrow> runtime_id_comparison \<Rightarrow>
    runtime_payload \<Rightarrow> bool \<Rightarrow> io_mode \<Rightarrow> runtime_ids \<Rightarrow> runtime_formula list \<Rightarrow> runtime_formula list \<Rightarrow> runtime_ids list" where
  "backend_direct_selected_ids = be_id_preferred_family"

definition backend_prepare_alternatives :: "(runtime_formula list \<Rightarrow> bool) \<Rightarrow> runtime_payload \<Rightarrow> bool \<Rightarrow> io_mode \<Rightarrow>
  runtime_formula list \<Rightarrow> runtime_ids list \<Rightarrow> runtime_formula list list" where
  "backend_prepare_alternatives = be_prepare_alternatives"

definition backend_direct_prepare_alternatives :: "(runtime_formula list \<Rightarrow> bool) \<Rightarrow> runtime_payload \<Rightarrow> bool \<Rightarrow> io_mode \<Rightarrow>
  runtime_formula list \<Rightarrow> runtime_ids list \<Rightarrow> runtime_formula list list" where
  "backend_direct_prepare_alternatives query code through mode A F =
    map (\<lambda>M. be_effective_basis query through mode (map code M) A) F"

definition backend_answer :: "(runtime_formula list \<Rightarrow> bool) \<Rightarrow> bool \<Rightarrow> runtime_formula list list \<Rightarrow> runtime_formula \<Rightarrow> bool" where
  "backend_answer = be_answer"

text \<open>The payload of an identifier is its pair of body and head formulas.
If all payloads are syntactically distinct, the search works directly on
identifiers and returns True with the family. Otherwise it searches distinct
payloads, recovers all their identifiers before comparing alternatives and
returns False. Basis preparation reuses this flag for every selected alternative.\<close>

definition backend_adaptive_selected_ids where
  "backend_adaptive_selected_ids query better code through mode N A C =
    (if distinct (map code N)
     then (True, backend_direct_selected_ids query better code through mode N A C)
     else (False, backend_selected_ids query better code through mode N A C))"

definition backend_prepare_selected where
  "backend_prepare_selected query code through mode A choice =
    (if fst choice then backend_direct_prepare_alternatives query code through mode A (snd choice)
     else backend_prepare_alternatives query code through mode A (snd choice))"

lemma adaptive_uses_direct_iff:
  "fst (backend_adaptive_selected_ids query better code through mode N A C) =
    distinct (map code N)"
  by (simp add: backend_adaptive_selected_ids_def)

theorem adaptive_family_correct:
  assumes sat: "formula_sat_backend query"
    and bridge: "\<And>M K. better M K = R (set M) (set K)"
  shows "set ` set (snd (backend_adaptive_selected_ids query better code through mode N A C)) =
    preferred_family R (id_output code through mode) (set N) (translate (set A)) (translate (set C))"
  by (cases "distinct (map code N)"; simp only: backend_adaptive_selected_ids_def if_True if_False
       snd_conv backend_direct_selected_ids_def backend_selected_ids_def formula_sat_backend.be_id_preferred_family_refines[OF sat]
       id_preferred_family_correct[where better=better and R=R, OF bridge] formula_sat_backend.be_selected_ids_correct[where better=better and R=R, OF sat bridge])

theorem adaptive_answer_correct:
  assumes sat: "formula_sat_backend query"
    and bridge: "\<And>M K. better M K = R (set M) (set K)"
  shows "backend_answer query some (backend_prepare_selected query code through mode A
       (backend_adaptive_selected_ids query better code through mode N A C)) p =
    (if some then denote p \<in> preferred_credulous R (id_output code through mode) (set N) (translate (set A)) (translate (set C))
     else denote p \<in> preferred_skeptical R (id_output code through mode) (set N) (translate (set A)) (translate (set C)))"
proof -
  let ?F = "be_id_preferred_family query better code through mode N A C"
  have direct: "be_answer query some (backend_direct_prepare_alternatives query code through mode A ?F) p =
    (if some then be_id_credulous query better code through mode N A C p
     else be_id_skeptical query better code through mode N A C p)"
    by (cases some; simp add: backend_direct_prepare_alternatives_def be_answer_def be_decide_def
          be_id_credulous_def be_id_skeptical_def list_ex_iff list_all_iff)
  show ?thesis
    by (cases "distinct (map code N)"; simp only: backend_adaptive_selected_ids_def backend_prepare_selected_def
        backend_direct_selected_ids_def backend_selected_ids_def backend_prepare_alternatives_def backend_answer_def
        fst_conv snd_conv if_True if_False direct formula_sat_backend.prepared_preferred_correct[where better=better and R=R, OF sat bridge]
        formula_sat_backend.be_id_credulous_correct[where better=better and R=R, OF sat bridge] formula_sat_backend.be_id_skeptical_correct[where better=better and R=R, OF sat bridge])
qed

export_code backend_adaptive_selected_ids backend_prepare_selected
  backend_direct_selected_ids backend_direct_prepare_alternatives
  backend_selected_ids backend_prepare_basis backend_prepare_alternatives backend_answer
  backend_tier_preference backend_decide backend_id_family backend_id_credulous backend_id_skeptical
  dimacs_cnf runtime_sat runtime_decide runtime_id_family runtime_id_preferred_skeptical runtime_id_favor
  Atom Bottom Neg Conj Disj Simple Basic Reusable Basic_Reusable
  in SML module_name IO_Backend_Engine file_prefix "io_backend_engine"
export_code backend_adaptive_selected_ids backend_prepare_selected
  backend_direct_selected_ids backend_direct_prepare_alternatives
  backend_selected_ids backend_prepare_basis backend_prepare_alternatives backend_answer
  backend_tier_preference backend_decide backend_id_family backend_id_credulous backend_id_skeptical checking SML

end
