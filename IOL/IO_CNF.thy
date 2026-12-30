theory IO_CNF
  imports IO_Propositional
begin

section \<open>Definitional CNF with structural auxiliary names\<close>

type_synonym 'a io_cnf = "('a \<times> bool) list list"
definition cnf_holds :: "('a \<Rightarrow> bool) \<Rightarrow> 'a io_cnf \<Rightarrow> bool" where
  "cnf_holds v cs = list_all (\<lambda>C. list_ex (\<lambda>(a,b). v a = b) C) cs"
definition cnf_sat :: "'a io_cnf \<Rightarrow> bool" where
  "cnf_sat cs \<longleftrightarrow> (\<exists>v. cnf_holds v cs)"
lemma cnf_sat_empty [simp]: "cnf_sat []"
  by (simp add: cnf_sat_def cnf_holds_def)
lemma cnf_sat_empty_clause:
  "[] \<in> set cs \<Longrightarrow> \<not> cnf_sat cs"
  by (fastforce simp: cnf_sat_def cnf_holds_def list_all_iff list_ex_iff)
lemma cnf_holds_append [simp]: "cnf_holds v (A @ B) = (cnf_holds v A \<and> cnf_holds v B)"
  by (simp add: cnf_holds_def)
lemma cnf_holds_Cons [simp]:
  "cnf_holds v (C # cs) = (list_ex (\<lambda>(a,b). v a = b) C \<and> cnf_holds v cs)"
  by (simp add: cnf_holds_def)
lemma cnf_holds_concat [simp]:
  "cnf_holds v (concat css) = (\<forall>cs\<in>set css. cnf_holds v cs)"
  by (induction css) (simp_all add: cnf_holds_def)

text \<open>In this Tseitin encoding, each subformula serves as its own variable
name. Equal subformulas share a name, and the formula constructors distinguish
atoms from auxiliary variables. Each occurrence contributes at most three
defining clauses. The separate numbering step preserves satisfiability.\<close>

fun cnf_definitions :: "'a pformula \<Rightarrow> 'a pformula io_cnf" where
  "cnf_definitions (Atom a) = []"
| "cnf_definitions Bottom = [[(Bottom,False)]]"
| "cnf_definitions (Neg p) =
    [[(Neg p,False),(p,False)], [(Neg p,True),(p,True)]] @ cnf_definitions p"
| "cnf_definitions (Conj p q) =
    [[(Conj p q,False),(p,True)], [(Conj p q,False),(q,True)],
      [(Conj p q,True),(p,False),(q,False)]] @ cnf_definitions p @ cnf_definitions q"
| "cnf_definitions (Disj p q) =
    [[(Disj p q,True),(p,False)], [(Disj p q,True),(q,False)],
      [(Disj p q,False),(p,True),(q,True)]] @ cnf_definitions p @ cnf_definitions q"

lemma cnf_definitions_model:
  "cnf_holds (holds v) (cnf_definitions p)"
  by (induction p) (auto simp: cnf_holds_def list_all_iff list_ex_iff)
lemma cnf_definitions_sound:
  "cnf_holds w (cnf_definitions p) \<Longrightarrow> w p = holds (\<lambda>a. w (Atom a)) p"
  by (induction p) (auto simp: cnf_holds_def list_all_iff list_ex_iff)

definition formula_cnf where
  "formula_cnf ps = concat (map (\<lambda>p. [(p,True)] # cnf_definitions p) ps)"
theorem formula_cnf_correct:
  "cnf_sat (formula_cnf ps) = satisfiable (set ps)"
proof
  assume "cnf_sat (formula_cnf ps)"
  then obtain w where w: "\<forall>p\<in>set ps. w p \<and> cnf_holds w (cnf_definitions p)"
    by (auto simp: cnf_sat_def formula_cnf_def cnf_holds_def list_all_iff list_ex_iff)
  have "\<forall>p\<in>set ps. holds (\<lambda>a. w (Atom a)) p"
    using w cnf_definitions_sound by blast
  thus "satisfiable (set ps)" by (auto simp: satisfiable_def)
next
  assume "satisfiable (set ps)"
  then obtain v where v: "\<forall>p\<in>set ps. holds v p" by (auto simp: satisfiable_def)
  have "cnf_holds (holds v) (formula_cnf ps)"
    using v by (simp add: formula_cnf_def cnf_definitions_model list_ex_iff)
  thus "cnf_sat (formula_cnf ps)" unfolding cnf_sat_def by blast
qed

section \<open>Numbering variables with zero-based natural numbers\<close>

fun cnf_index :: "'a list \<Rightarrow> 'a \<Rightarrow> nat" where
  "cnf_index [] a = 0"
| "cnf_index (x # xs) a = (if x = a then 0 else Suc (cnf_index xs a))"
lemma cnf_index_bound:
  "a \<in> set xs \<Longrightarrow> cnf_index xs a < length xs"
  by (induction xs) auto
lemma cnf_index_nth:
  "a \<in> set xs \<Longrightarrow> xs ! cnf_index xs a = a"
  by (induction xs) auto

definition cnf_variables where
  "cnf_variables cs = remdups (map fst (concat cs))"
lemma cnf_variables_set:
  "set (cnf_variables cs) = {a. \<exists>C\<in>set cs. \<exists>b. (a,b) \<in> set C}"
  by (force simp: cnf_variables_def image_iff)
definition number_cnf :: "'a io_cnf \<Rightarrow> nat io_cnf" where
  "number_cnf cs = map (map (\<lambda>(a,b). (cnf_index (cnf_variables cs) a,b))) cs"
lemma cnf_number_holds:
  "cnf_holds v (number_cnf cs) =
    cnf_holds (\<lambda>a. v (cnf_index (cnf_variables cs) a)) cs"
  by (auto simp: cnf_holds_def number_cnf_def list_all_iff list_ex_iff split: prod.splits)
lemma cnf_holds_cong:
  assumes agree: "\<And>C a b. C \<in> set cs \<Longrightarrow> (a,b) \<in> set C \<Longrightarrow> v a = w a"
  shows "cnf_holds v cs = cnf_holds w cs"
  unfolding cnf_holds_def
proof (rule list_all_cong[OF refl])
  fix C assume c: "C \<in> set cs"
  show "list_ex (\<lambda>(a,b). v a = b) C = list_ex (\<lambda>(a,b). w a = b) C"
  proof (rule list_ex_cong[OF refl])
    fix l assume l: "l \<in> set C"
    obtain a b where pair: "l = (a,b)" by (cases l) auto
    have mem: "(a,b) \<in> set C" using l pair by simp
    have eq: "v a = w a" by (rule agree[OF c mem])
    show "(case l of (a,b) \<Rightarrow> v a = b) = (case l of (a,b) \<Rightarrow> w a = b)"
      by (simp add: pair eq)
  qed
qed
lemma cnf_number_extension:
  "cnf_holds (\<lambda>n. v (cnf_variables cs ! n)) (number_cnf cs) = cnf_holds v cs"
proof (unfold cnf_number_holds, rule cnf_holds_cong)
  fix C a b assume c: "C \<in> set cs" and l: "(a,b) \<in> set C"
  have mem: "a \<in> set (cnf_variables cs)" using c l by (force simp: cnf_variables_set)
  show "v (cnf_variables cs ! cnf_index (cnf_variables cs) a) = v a"
    by (simp add: cnf_index_nth[OF mem])
qed
theorem number_cnf_correct: "cnf_sat (number_cnf cs) = cnf_sat cs"
proof
  assume "cnf_sat (number_cnf cs)"
  then obtain v where v: "cnf_holds v (number_cnf cs)" unfolding cnf_sat_def by blast
  have "cnf_holds (\<lambda>a. v (cnf_index (cnf_variables cs) a)) cs"
    using v by (simp only: cnf_number_holds)
  thus "cnf_sat cs" unfolding cnf_sat_def by blast
next
  assume "cnf_sat cs"
  then obtain v where v: "cnf_holds v cs" unfolding cnf_sat_def by blast
  have "cnf_holds (\<lambda>n. v (cnf_variables cs ! n)) (number_cnf cs)"
    using v by (simp only: cnf_number_extension)
  thus "cnf_sat (number_cnf cs)" unfolding cnf_sat_def by blast
qed
lemma number_cnf_bounds:
  assumes "C \<in> set (number_cnf cs)" "(n,b) \<in> set C"
  shows "n < length (cnf_variables cs)"
proof -
  obtain D a where d: "D \<in> set cs" "(a,b) \<in> set D"
    "n = cnf_index (cnf_variables cs) a"
    using assms by (auto simp: number_cnf_def image_iff split: prod.splits)
  have mem: "a \<in> set (cnf_variables cs)" using d(1,2) by (force simp: cnf_variables_set)
  show ?thesis using cnf_index_bound[OF mem] d(3) by auto
qed

definition compile_cnf :: "'a pformula list \<Rightarrow> nat io_cnf" where
  "compile_cnf ps = number_cnf (formula_cnf ps)"
theorem compile_cnf_correct:
  "cnf_sat (compile_cnf ps) = satisfiable (set ps)"
  by (simp only: compile_cnf_def number_cnf_correct formula_cnf_correct)

section \<open>Partial solver contract and a verified total fallback\<close>

locale partial_cnf_backend =
  fixes solve :: "nat io_cnf \<Rightarrow> bool option"
  assumes conclusive_correct: "\<And>cs b. solve cs = Some b \<Longrightarrow> b = cnf_sat cs"
begin

definition backend_sat where
  "backend_sat ps = (case solve (compile_cnf ps) of None \<Rightarrow> prop_sat ps | Some b \<Rightarrow> b)"
theorem backend_sat_correct:
  "backend_sat ps = satisfiable (set ps)"
proof (cases "solve (compile_cnf ps)")
  case None
  show ?thesis by (simp add: backend_sat_def None prop_sat_correct)
next
  case (Some b)
  have eq: "b = cnf_sat (compile_cnf ps)" by (rule conclusive_correct[OF Some])
  show ?thesis by (simp add: backend_sat_def Some eq compile_cnf_correct)
qed
theorem backend_sat_refines: "backend_sat ps = prop_sat ps"
  by (simp only: backend_sat_correct prop_sat_correct)

end

section \<open>Encoder export\<close>

text \<open>A literal on variable n has DIMACS index n+1. Its sign encodes the
polarity, leaving zero available as the clause terminator.\<close>

fun cnf_signed :: "(nat \<times> bool) \<Rightarrow> integer" where
  "cnf_signed (n,b) = (if b then integer_of_nat (Suc n) else - integer_of_nat (Suc n))"
definition cnf_unsigned :: "integer \<Rightarrow> nat \<times> bool" where
  "cnf_unsigned z = (nat_of_integer (abs z) - 1, 0 < z)"
lemma cnf_signed_roundtrip:
  "cnf_unsigned (cnf_signed l) = l"
proof -
  obtain n b where pair: "l = (n,b)" by (cases l) auto
  have pos: "(0::integer) < integer_of_nat (Suc n)"
    by (simp only: integer_of_nat_eq_of_nat of_nat_0_less_iff zero_less_Suc)
  have nonneg: "(0::integer) \<le> integer_of_nat (Suc n)"
    by (rule less_imp_le[OF pos])
  have neg: "\<not> (0::integer) < - integer_of_nat (Suc n)"
    using nonneg by linarith
  show ?thesis by (cases b)
    (simp_all only: pair cnf_signed.simps cnf_unsigned_def if_True if_False
      abs_minus abs_of_nonneg[OF nonneg] nat_of_integer_integer_of_nat diff_Suc_1 pos neg)
qed
lemma cnf_signed_nonzero: "cnf_signed l \<noteq> 0"
proof
  assume z: "cnf_signed l = 0"
  have pair: "l = (0,False)"
    using cnf_signed_roundtrip[of l] z by (simp add: cnf_unsigned_def)
  show False using z by (simp add: pair integer_of_nat_eq_of_nat)
qed

definition string_compile_cnf :: "String.literal pformula list \<Rightarrow> nat io_cnf" where
  "string_compile_cnf = compile_cnf"
definition dimacs_cnf :: "String.literal pformula list \<Rightarrow> integer list list" where
  "dimacs_cnf ps = map (map cnf_signed) (compile_cnf ps)"
theorem dimacs_cnf_roundtrip:
  "map (map cnf_unsigned) (dimacs_cnf ps) = compile_cnf ps"
  by (simp add: dimacs_cnf_def map_map comp_def cnf_signed_roundtrip split_def)
lemma dimacs_cnf_nonzero:
  assumes c: "C \<in> set (dimacs_cnf ps)" and z: "z \<in> set C"
  shows "z \<noteq> 0"
proof -
  obtain D where c: "C = map cnf_signed D"
    using c by (auto simp only: dimacs_cnf_def set_map image_iff)
  obtain l where eq: "z = cnf_signed l"
    using z c by (auto simp only: set_map image_iff)
  show ?thesis unfolding eq by (rule cnf_signed_nonzero)
qed
corollary dimacs_cnf_correct:
  "cnf_sat (map (map cnf_unsigned) (dimacs_cnf ps)) = satisfiable (set ps)"
  by (simp only: dimacs_cnf_roundtrip compile_cnf_correct)
export_code string_compile_cnf dimacs_cnf Atom Bottom Neg Conj Disj
  in SML module_name IO_CNF_Encoder file_prefix "io_cnf_encoder"
export_code dimacs_cnf checking SML

end
