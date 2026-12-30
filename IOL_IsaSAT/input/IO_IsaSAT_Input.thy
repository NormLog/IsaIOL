theory IO_IsaSAT_Input
  imports "IO_Automation.IO_CNF" "Entailment_Definition.Partial_Herbrand_Interpretation"
begin

section \<open>Connecting the verified CNF encoder to IsaSAT\<close>

fun isasat_literal :: "(nat \<times> bool) \<Rightarrow> nat literal" where
  "isasat_literal (n,True) = Clausal_Logic.Pos n"
| "isasat_literal (n,False) = Clausal_Logic.Neg n"
definition isasat_clauses where
  "isasat_clauses cs = mset (map (\<lambda>C. mset (map isasat_literal C)) cs)"
definition isasat_interp where
  "isasat_interp v = {L. case L of Clausal_Logic.Pos n \<Rightarrow> v n | Clausal_Logic.Neg n \<Rightarrow> \<not> v n}"

lemma isasat_interp_consistent: "consistent_interp (isasat_interp v)"
  unfolding consistent_interp_def isasat_interp_def
  by (auto split: literal.splits)
lemma isasat_interp_total: "total_over_m (isasat_interp v) cs"
  by (auto simp: total_over_m_def total_over_set_def isasat_interp_def)
lemma isasat_literal_interp:
  "(isasat_literal l \<in> isasat_interp v) = (case l of (n,b) \<Rightarrow> v n = b)"
proof -
  obtain n b where pair: "l = (n,b)" by (cases l) auto
  show ?thesis by (cases b) (simp_all add: pair isasat_interp_def)
qed
lemma isasat_interp_holds:
  "isasat_interp v \<Turnstile>s set_mset (isasat_clauses cs) \<longleftrightarrow> cnf_holds v cs"
  by (simp add: isasat_clauses_def true_clss_def true_cls_def
      cnf_holds_def list_all_iff list_ex_iff isasat_literal_interp)

lemma isasat_literal_value:
  assumes con: "consistent_interp I" and lit: "isasat_literal (n,b) \<in> I"
  shows "(Clausal_Logic.Pos n \<in> I) = b"
proof (cases b)
  case True
  show ?thesis using lit True by simp
next
  case False
  have neg: "Clausal_Logic.Neg n \<in> I" using lit False by simp
  have "- (Clausal_Logic.Neg n) \<notin> I"
    using con neg unfolding consistent_interp_def by blast
  thus ?thesis using False by simp
qed

theorem isasat_clauses_correct:
  "Partial_Herbrand_Interpretation.satisfiable (set_mset (isasat_clauses cs)) = cnf_sat cs"
proof
  assume "Partial_Herbrand_Interpretation.satisfiable (set_mset (isasat_clauses cs))"
  then obtain I where i: "I \<Turnstile>s set_mset (isasat_clauses cs)" "consistent_interp I"
    unfolding Partial_Herbrand_Interpretation.satisfiable_def by blast
  have each: "list_ex (\<lambda>(n,b). (Clausal_Logic.Pos n \<in> I) = b) C"
    if c: "C \<in> set cs" for C
  proof -
    have "\<exists>l\<in>set C. isasat_literal l \<in> I"
      using i(1) c by (auto simp: isasat_clauses_def true_clss_def true_cls_def)
    then obtain l where l: "l \<in> set C" "isasat_literal l \<in> I" by blast
    obtain n b where pair: "l = (n,b)" by (cases l) auto
    have lit: "isasat_literal (n,b) \<in> I" using l(2) pair by simp
    have lit_value: "(Clausal_Logic.Pos n \<in> I) = b"
      by (rule isasat_literal_value[OF i(2) lit])
    show ?thesis unfolding list_ex_iff
    proof (rule bexI[where x="(n,b)"])
      show "(case (n,b) of (n,b) \<Rightarrow> (Clausal_Logic.Pos n \<in> I) = b)"
        using lit_value by simp
      show "(n,b) \<in> set C" using l(1) pair by simp
    qed
  qed
  have "cnf_holds (\<lambda>n. Clausal_Logic.Pos n \<in> I) cs"
    using each by (simp add: cnf_holds_def list_all_iff)
  thus "cnf_sat cs" unfolding cnf_sat_def by blast
next
  assume "cnf_sat cs"
  then obtain v where v: "cnf_holds v cs" unfolding cnf_sat_def by blast
  have h: "isasat_interp v \<Turnstile>s set_mset (isasat_clauses cs)"
    using v by (simp only: isasat_interp_holds)
  show "Partial_Herbrand_Interpretation.satisfiable (set_mset (isasat_clauses cs))"
    unfolding Partial_Herbrand_Interpretation.satisfiable_def
    using h isasat_interp_consistent[of v] isasat_interp_total[of v] by blast
qed

ML \<open>
  val _ = if null (Thm_Deps.all_oracles @{thms isasat_clauses_correct})
    then () else error "IsaSAT input bridge depends on a proof oracle";
\<close>

end
