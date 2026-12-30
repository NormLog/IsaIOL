theory IO_String_Interface
  imports IO_Norm_Identities
begin

section \<open>Standalone interfaces with runtime atom names\<close>

text \<open>The Standard ML export represents atom names and source identifiers
as native strings. Each reference SAT call collects its vocabulary from
the formulas it receives, including atoms that occur only in a query or a
constraint. Callers need no separate vocabulary declaration.\<close>

text \<open>Generated Standard ML uses native string equality. For evaluation
inside Isabelle, runtime_literal_equal_zero handles comparisons with the
empty string. These cases arise when two names agree up to the end of the
shorter one.\<close>

lemma runtime_literal_equal_zero [code]:
  "HOL.equal (0::String.literal) 0 = True"
  "HOL.equal (0::String.literal) (String.Literal b0 b1 b2 b3 b4 b5 b6 s) = False"
  "HOL.equal (String.Literal b0 b1 b2 b3 b4 b5 b6 s) (0::String.literal) = False"
  by (simp_all add: equal)

declare String.equal_literal [code]

type_synonym runtime_formula = "String.literal pformula"
type_synonym runtime_norm = "runtime_formula \<times> runtime_formula"
type_synonym runtime_comparison = "runtime_norm list \<Rightarrow> runtime_norm list \<Rightarrow> bool"
type_synonym runtime_ids = "String.literal list"
type_synonym runtime_id_comparison = "runtime_ids \<Rightarrow> runtime_ids \<Rightarrow> bool"
type_synonym runtime_payload = "String.literal \<Rightarrow> runtime_norm"

definition runtime_sat :: "runtime_formula list \<Rightarrow> bool" where
  "runtime_sat = prop_sat"
definition runtime_decide :: "bool \<Rightarrow> io_mode \<Rightarrow> runtime_norm list \<Rightarrow>
    runtime_formula list \<Rightarrow> runtime_formula \<Rightarrow> bool" where
  "runtime_decide through mode N A p = mus_decide through mode (remdups N) A p"
definition runtime_family :: "bool \<Rightarrow> io_mode \<Rightarrow> runtime_norm list \<Rightarrow>
    runtime_formula list \<Rightarrow> runtime_formula list \<Rightarrow> runtime_norm list list" where
  "runtime_family = mus_family"
definition runtime_credulous :: "bool \<Rightarrow> io_mode \<Rightarrow> runtime_norm list \<Rightarrow>
    runtime_formula list \<Rightarrow> runtime_formula list \<Rightarrow> runtime_formula \<Rightarrow> bool" where
  "runtime_credulous = mus_credulous"
definition runtime_skeptical :: "bool \<Rightarrow> io_mode \<Rightarrow> runtime_norm list \<Rightarrow>
    runtime_formula list \<Rightarrow> runtime_formula list \<Rightarrow> runtime_formula \<Rightarrow> bool" where
  "runtime_skeptical = mus_skeptical"
definition runtime_preferred_family :: "runtime_comparison \<Rightarrow> bool \<Rightarrow> io_mode \<Rightarrow>
    runtime_norm list \<Rightarrow> runtime_formula list \<Rightarrow> runtime_formula list \<Rightarrow> runtime_norm list list" where
  "runtime_preferred_family = exec_preferred_family"
definition runtime_preferred_credulous :: "runtime_comparison \<Rightarrow> bool \<Rightarrow> io_mode \<Rightarrow>
    runtime_norm list \<Rightarrow> runtime_formula list \<Rightarrow> runtime_formula list \<Rightarrow> runtime_formula \<Rightarrow> bool" where
  "runtime_preferred_credulous = exec_preferred_credulous"
definition runtime_preferred_skeptical :: "runtime_comparison \<Rightarrow> bool \<Rightarrow> io_mode \<Rightarrow>
    runtime_norm list \<Rightarrow> runtime_formula list \<Rightarrow> runtime_formula list \<Rightarrow> runtime_formula \<Rightarrow> bool" where
  "runtime_preferred_skeptical = exec_preferred_skeptical"
definition runtime_favor :: "runtime_norm \<Rightarrow> runtime_comparison" where
  "runtime_favor = exec_favor"

definition runtime_id_family :: "runtime_payload \<Rightarrow> bool \<Rightarrow> io_mode \<Rightarrow>
    runtime_ids \<Rightarrow> runtime_formula list \<Rightarrow> runtime_formula list \<Rightarrow> runtime_ids list" where
  "runtime_id_family = id_family"
definition runtime_id_preferred_family :: "runtime_id_comparison \<Rightarrow> runtime_payload \<Rightarrow>
    bool \<Rightarrow> io_mode \<Rightarrow> runtime_ids \<Rightarrow> runtime_formula list \<Rightarrow>
    runtime_formula list \<Rightarrow> runtime_ids list" where
  "runtime_id_preferred_family = id_preferred_family"
definition runtime_id_preferred_credulous :: "runtime_id_comparison \<Rightarrow> runtime_payload \<Rightarrow>
    bool \<Rightarrow> io_mode \<Rightarrow> runtime_ids \<Rightarrow> runtime_formula list \<Rightarrow>
    runtime_formula list \<Rightarrow> runtime_formula \<Rightarrow> bool" where
  "runtime_id_preferred_credulous = id_preferred_credulous"
definition runtime_id_preferred_skeptical :: "runtime_id_comparison \<Rightarrow> runtime_payload \<Rightarrow>
    bool \<Rightarrow> io_mode \<Rightarrow> runtime_ids \<Rightarrow> runtime_formula list \<Rightarrow>
    runtime_formula list \<Rightarrow> runtime_formula \<Rightarrow> bool" where
  "runtime_id_preferred_skeptical = id_preferred_skeptical"
definition runtime_id_favor :: "String.literal \<Rightarrow> runtime_id_comparison" where
  "runtime_id_favor = id_favor"

section \<open>Connections to the semantic development\<close>

theorem runtime_sat_correct:
  "runtime_sat ps = satisfiable (set ps)"
  by (simp only: runtime_sat_def prop_sat_correct)
theorem runtime_decide_correct:
  "runtime_decide through mode N A p \<longleftrightarrow>
    denote p \<in> effective_output through mode (translate_norms (set N)) (translate (set A))"
  by (simp only: runtime_decide_def mus_decide_correct set_remdups)
theorem runtime_family_correct:
  "family_translation (runtime_family through mode N A C) =
    maxfamily (effective_output through mode) (translate_norms (set N)) (translate (set A)) (translate (set C))"
  by (simp only: runtime_family_def mus_family_correct)
theorem runtime_credulous_correct:
  "runtime_credulous through mode N A C p \<longleftrightarrow>
    denote p \<in> credulous (effective_output through mode)
      (maxfamily (effective_output through mode) (translate_norms (set N)) (translate (set A)) (translate (set C)))
      (translate (set A))"
  by (simp only: runtime_credulous_def mus_credulous_correct)
theorem runtime_skeptical_correct:
  "runtime_skeptical through mode N A C p \<longleftrightarrow>
    denote p \<in> skeptical (effective_output through mode)
      (maxfamily (effective_output through mode) (translate_norms (set N)) (translate (set A)) (translate (set C)))
      (translate (set A))"
  by (simp only: runtime_skeptical_def mus_skeptical_correct)
theorem runtime_preferred_skeptical_correct:
  assumes bridge: "\<And>M K. better M K = R (translate_norms (set M)) (translate_norms (set K))"
  shows "runtime_preferred_skeptical better through mode N A C p \<longleftrightarrow>
    denote p \<in> preferred_skeptical R (effective_output through mode)
      (translate_norms (set N)) (translate (set A)) (translate (set C))"
  unfolding runtime_preferred_skeptical_def
  by (rule exec_preferred_skeptical_correct) (rule bridge)
theorem runtime_id_family_correct:
  "set ` set (runtime_id_family code through mode N A C) =
    maxfamily (id_output code through mode) (set N) (translate (set A)) (translate (set C))"
  by (simp only: runtime_id_family_def id_family_correct)
theorem runtime_id_preferred_skeptical_correct:
  assumes bridge: "\<And>M K. better M K = R (set M) (set K)"
  shows "runtime_id_preferred_skeptical better code through mode N A C p \<longleftrightarrow>
    denote p \<in> preferred_skeptical R (id_output code through mode)
      (set N) (translate (set A)) (translate (set C))"
  unfolding runtime_id_preferred_skeptical_def
  by (rule id_preferred_skeptical_correct) (rule bridge)

export_code runtime_sat runtime_decide runtime_family runtime_credulous runtime_skeptical
  runtime_preferred_family runtime_preferred_credulous runtime_preferred_skeptical runtime_favor
  runtime_id_family runtime_id_preferred_family runtime_id_preferred_credulous
  runtime_id_preferred_skeptical runtime_id_favor
  Atom Bottom Neg Conj Disj Simple Basic Reusable Basic_Reusable
  in SML module_name IO_Runtime_Engine file_prefix "io_runtime_engine"
export_code runtime_sat runtime_decide runtime_family runtime_credulous runtime_skeptical
  runtime_preferred_family runtime_preferred_credulous runtime_preferred_skeptical
  runtime_id_family runtime_id_preferred_family runtime_id_preferred_credulous
  runtime_id_preferred_skeptical checking SML


section \<open>Proof-producing runtime-vocabulary regressions\<close>

lemma runtime_nat_sat:
  "prop_sat [Atom (7::nat), Neg (Atom 2)]"
  by code_simp

lemma runtime_nat_unsat:
  "\<not> prop_sat [Atom (7::nat), Neg (Atom 7)]"
  by code_simp

lemma runtime_sat_empty:
  "runtime_sat []"
  by code_simp

lemma runtime_sat_bottom:
  "\<not> runtime_sat [Bottom]"
  by code_simp

lemma runtime_sat_three_names:
  "runtime_sat [Atom (STR ''rain''), Neg (Atom (STR ''sprinkler'')), Atom (STR ''wet'')]"
  by code_simp

lemma runtime_support_duplicates:
  "length (support_atoms [Atom (STR ''rain''), Neg (Atom (STR ''rain'')), Bottom]) = 1"
  by code_simp

lemma runtime_fresh_query:
  "\<not> runtime_decide False Simple [] [] (Atom (STR ''query_only''))"
  by code_simp

lemma runtime_throughput_fresh_input:
  "runtime_decide True Simple [] [Atom (STR ''input_only'')] (Atom (STR ''input_only''))"
  by code_simp

lemma runtime_reusable_chain:
  "runtime_decide False Reusable
    [(Atom (STR ''rain''), Atom (STR ''wet'')), (Atom (STR ''wet''), Atom (STR ''cold''))]
    [Atom (STR ''rain'')] (Atom (STR ''cold''))"
  by code_simp

lemma runtime_simple_chain:
  "\<not> runtime_decide False Simple
    [(Atom (STR ''rain''), Atom (STR ''wet'')), (Atom (STR ''wet''), Atom (STR ''cold''))]
    [Atom (STR ''rain'')] (Atom (STR ''cold''))"
  by code_simp

lemma runtime_fresh_constraint:
  "runtime_family False Simple [(Neg Bottom, Atom (STR ''wet''))] [] [Atom (STR ''constraint_only'')]
    = [[(Neg Bottom, Atom (STR ''wet''))]]"
  by code_simp

lemma runtime_empty_skeptical:
  "runtime_skeptical False Simple [] [] [Bottom] (Atom (STR ''query_only''))"
  by code_simp

lemma runtime_empty_credulous:
  "\<not> runtime_credulous False Simple [] [] [Bottom] (Atom (STR ''query_only''))"
  by code_simp

lemma runtime_sat_empty_name:
  "runtime_sat [Atom (STR ''''), Neg (Atom (STR ''r''))]"
  by code_simp

lemma runtime_sat_prefix_names:
  "runtime_sat [Atom (STR ''rain''), Neg (Atom (STR ''rainfall''))]"
  by code_simp

lemmas runtime_regressions =
  runtime_nat_sat runtime_nat_unsat runtime_sat_empty runtime_sat_bottom runtime_sat_three_names
  runtime_support_duplicates runtime_fresh_query runtime_throughput_fresh_input
  runtime_reusable_chain runtime_simple_chain runtime_fresh_constraint
  runtime_empty_skeptical runtime_empty_credulous runtime_sat_empty_name runtime_sat_prefix_names

end
