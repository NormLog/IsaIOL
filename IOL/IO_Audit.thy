theory IO_Audit
  imports IO_Backend_Engine
begin

text \<open>The audit checks the proof dependencies of the theorems listed in
checked_results and rejects skipped proofs and proof oracles. Theorems in
the formula_sat_backend locale assume that the supplied SAT function decides
satisfiability. Each concrete backend must justify this assumption.\<close>

ML \<open>
  val checked_results = @{thms
    formula_sat_backend.be_fiber_family_correct formula_sat_backend.be_selected_ids_correct
    backend_prepare_basis_correct backend_decide_correct
    formula_sat_backend.prepared_ordinary_correct adaptive_uses_direct_iff adaptive_family_correct adaptive_answer_correct
    formula_sat_backend.prepared_preferred_correct
    exec_tier_preference_correct backend_tier_preference_correct tier_preference_nontransitive_example
    strict_tier_preference_increases tier_preferred_sets_nonempty tier_preferred_family_nonempty
    formula_sat_backend.tier_credulous_correct formula_sat_backend.tier_skeptical_correct
    formula_sat_backend.be_run3_refines formula_sat_backend.be_B2_refines
    formula_sat_backend.be_effective_basis_refines formula_sat_backend.be_decide_correct
    formula_sat_backend.be_id_family_correct formula_sat_backend.be_id_skeptical_correct
    formula_sat_backend.be_id_credulous_correct
    cnf_sat_empty cnf_sat_empty_clause cnf_signed_roundtrip cnf_signed_nonzero dimacs_cnf_nonzero dimacs_cnf_roundtrip dimacs_cnf_correct
    cnf_definitions_model cnf_definitions_sound formula_cnf_correct
    cnf_index_bound cnf_index_nth cnf_number_holds cnf_number_extension
    number_cnf_correct number_cnf_bounds compile_cnf_correct
    partial_cnf_backend.backend_sat_correct partial_cnf_backend.backend_sat_refines
    holds_local support_atoms_set support_atoms_distinct holds_support
    support_valuations_complete support_valuations_default support_valuations_length support_model_extension
    runtime_literal_equal_zero runtime_sat_correct runtime_decide_correct runtime_family_correct runtime_credulous_correct runtime_skeptical_correct
    runtime_preferred_skeptical_correct runtime_id_family_correct runtime_id_preferred_skeptical_correct runtime_regressions
    maximals_coverage_correct
    norm_fiber_image norm_fiber_extensive identified_maxfamily_fiber_closed
    identified_maxfamily_image_member identified_maxfamily_fiber_member identified_maxfamily_image
    identified_ordinary_credulous identified_ordinary_skeptical preferred_inverse_image
    identified_preferred_family_image identified_preferred_output_transport identity_preference_not_quotient
    id_output_identified id_consistent_correct id_subset_correct id_prefer_refines preferred_supersets
    id_family_correct id_decide_correct id_preferred_family_correct
    id_preferred_credulous_correct id_preferred_skeptical_correct
    id_favor_correct identity_regressions
    preferred_output_is_gout preferred_credulous_is_gout preferred_skeptical_is_gout
    ordinary_credulous_is_gout ordinary_skeptical_is_gout preferred_without_preferences
    preferred_aggregation_bounds preferred_family_sound preferred_empty_family
    pointwise_lift_refl pointwise_lift_trans preferred_sets_nonempty preferred_family_nonempty
    gout_representation_correct preferred_basis_correct exec_prefer_refines
    exec_preferred_family_correct exec_preferred_credulous_correct exec_preferred_skeptical_correct
    favor_norm_preorder exec_favor_correct preferred_regressions
    mus_single_deletion mus_formula_image finite_unsat_has_mus
    exec_mus_test_correct exec_muses_correct concrete_mus_enumerator
    unsat_support_weak mus_supports_sound mus_supports_cover minimal_weak_MUS_complete
    weak_family_basis_correct mus_weak_family_correct mus_B2_with_translation
    mus_B2_with_correct exec_MUS_B2_correct exec_MUS_B2_refines
    mus_basis_correct mus_effective_basis_correct mus_decide_refines mus_decide_correct
    mus_consistent_refines mus_family_refines mus_family_correct
    mus_credulous_correct mus_skeptical_correct mus_regressions
    maximals_descend_correct exec_prune_correct exec_descend_refines exec_maximals_refines
    exec_consistent_correct exec_family_correct exec_credulous_correct exec_skeptical_correct
    exec_entails_correct exec_B1_correct exec_B2_correct
    exec_run3_refines exec_run3_terminates exec_B3_correct
    exec_basis_correct exec_effective_basis_correct exec_decide_correct executable_examples
    consequence_connection satisfiable_connection prop_B1_connection prop_B1_correct
    denote_reify denote_surjective consequence_translation truth_table_correct
    prop_sat_correct prop_sat_interface translate_prop_basis prop_basis_correct
    prop_basis_finite prop_decide_correct truth_table_examples
    B1_correct B2_correct B3_correct B4_correct
    run3_terminates finite_B1 finite_B2 finite_B3 finite_B4
    throughput1_correct throughput2_reduction throughput3_reduction throughput4_reduction
    select_correct constrained_selection_correct
    credulous_SAT_correct skeptical_SAT_correct generalized_output_correct
    basis_correct basis_finite effective_basis_correct effective_basis_finite
    sat_oracle.oracle_basis_eq sat_oracle.compute_basis_eq sat_oracle.oracle_reusable_terminates
    sat_oracle.compute_family_correct sat_oracle.decide_correct
    sat_oracle.decide_credulous_correct sat_oracle.decide_skeptical_correct};
  val _ = if null (Thm_Deps.all_oracles checked_results) then ()
    else error "Certification theorem depends on a proof oracle";
\<close>

end
