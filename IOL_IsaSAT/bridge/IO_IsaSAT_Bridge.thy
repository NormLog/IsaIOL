theory IO_IsaSAT_Bridge
  imports "IO_IsaSAT_Syntax.IO_IsaSAT_Input"
    "IsaSAT.IsaSAT"
begin

section \<open>Conclusive solver answers and UNKNOWN\<close>

lemma isasat_boolean_correct:
  assumes range: "isasat_input_bounded
    (mset_set (\<Union>C\<in>set (map (map isasat_literal) cs). atm_of ` set C))"
  shows "IsaSAT_bounded_heur opts hint (map (map isasat_literal) cs) \<le>
    SPEC (\<lambda>(unknown,(unsat,model,stats)). \<not> unknown \<longrightarrow> (\<not> unsat) = cnf_sat cs)"
proof -
  note h = IsaSAT_bounded_heur_model_if_sat[OF range, of opts hint]
  have cnf: "mset `# mset (map (map isasat_literal) cs) = isasat_clauses cs"
    by (simp add: isasat_clauses_def)
  have sat_eq: "Partial_Herbrand_Interpretation.satisfiable
      ((\<lambda>C. isasat_literal `# mset C) ` set cs) = cnf_sat cs"
    using isasat_clauses_correct[of cs] by (simp add: isasat_clauses_def)
  show ?thesis
    by (rule order_trans[OF h])
       (auto simp: model_if_satisfiable_bounded_def model_stat_rel_def
         pw_le_iff refine_pw_simps cnf sat_eq split: if_splits)
qed

definition isasat_query where
  "isasat_query opts hint cs = (if isasat_input_bounded
    (mset_set (\<Union>C\<in>set (map (map isasat_literal) cs). atm_of ` set C))
    then do {
      (unknown,(unsat,model,stats)) \<leftarrow> IsaSAT_bounded_heur opts hint (map (map isasat_literal) cs);
      RETURN (if unknown then None else Some (\<not> unsat))
    } else RETURN None)"

theorem isasat_query_correct:
  "isasat_query opts hint cs \<le> SPEC (\<lambda>r. case r of None \<Rightarrow> True | Some b \<Rightarrow> b = cnf_sat cs)"
proof (cases "isasat_input_bounded
    (mset_set (\<Union>C\<in>set (map (map isasat_literal) cs). atm_of ` set C))")
  case True
  show ?thesis unfolding isasat_query_def if_P[OF True]
    by (rule bind_rule, rule order_trans[OF isasat_boolean_correct[OF True]])
       (auto simp: pw_le_iff refine_pw_simps split: prod.splits if_splits)
next
  case False
  show ?thesis unfolding isasat_query_def if_not_P[OF False]
    by (simp add: pw_le_iff refine_pw_simps)
qed

corollary isasat_formula_query_correct:
  "isasat_query opts hint (compile_cnf ps) \<le>
    SPEC (\<lambda>r. case r of None \<Rightarrow> True | Some b \<Rightarrow> b = IO_Propositional.satisfiable (set ps))"
  using isasat_query_correct[of opts hint "compile_cnf ps"]
  by (simp only: compile_cnf_correct)

text \<open>For each clause list cs, the deterministic result solve cs must be
among the results allowed by isasat_query opts hint cs. The query returns
None for an out-of-range input or an inconclusive solver answer. Every
result Some b agrees with the satisfiability of cs. This establishes the
partial_cnf_backend contract, whose backend_sat procedure uses the reference
truth-table solver when the result is None.\<close>

theorem isasat_engine_contract:
  assumes implementation: "\<And>cs. RETURN (solve cs) \<le> isasat_query opts hint cs"
  shows "partial_cnf_backend solve"
proof
  fix cs b assume answer: "solve cs = Some b"
  have h: "RETURN (solve cs) \<le>
      SPEC (\<lambda>r. case r of None \<Rightarrow> True | Some b \<Rightarrow> b = cnf_sat cs)"
    by (rule order_trans[OF implementation isasat_query_correct])
  show "b = cnf_sat cs"
    using h answer by (auto simp: pw_le_iff refine_pw_simps)
qed

ML \<open>
  val _ = if null (Thm_Deps.all_oracles @{thms
    isasat_clauses_correct isasat_boolean_correct isasat_query_correct isasat_formula_query_correct isasat_engine_contract})
    then () else error "IsaSAT bridge depends on a proof oracle";
\<close>

end
