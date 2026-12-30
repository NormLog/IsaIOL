theory IO_Propositional
  imports IO_Certified
begin

section \<open>Concrete propositional formulas\<close>

datatype 'a pformula = Atom 'a | Bottom | Neg "'a pformula"
  | Conj "'a pformula" "'a pformula" | Disj "'a pformula" "'a pformula"

fun holds :: "('a \<Rightarrow> bool) \<Rightarrow> 'a pformula \<Rightarrow> bool" where
  "holds v (Atom a) = v a"
| "holds v Bottom = False"
| "holds v (Neg p) = (\<not> holds v p)"
| "holds v (Conj p q) = (holds v p \<and> holds v q)"
| "holds v (Disj p q) = (holds v p \<or> holds v q)"

definition denote :: "'a pformula \<Rightarrow> ('a \<Rightarrow> bool) form" where
  "denote p = {v. holds v p}"
definition translate :: "'a pformula set \<Rightarrow> ('a \<Rightarrow> bool) form set" where
  "translate A = denote ` A"
definition translate_norms :: "('a pformula \<times> 'a pformula) set \<Rightarrow> ('a \<Rightarrow> bool) norms" where
  "translate_norms N = (\<lambda>(p,q). (denote p, denote q)) ` N"
definition consequence :: "'a pformula set \<Rightarrow> 'a pformula set" where
  "consequence A = {p. \<forall>v. (\<forall>q\<in>A. holds v q) \<longrightarrow> holds v p}"
definition satisfiable :: "'a pformula set \<Rightarrow> bool" where
  "satisfiable A \<longleftrightarrow> (\<exists>v. \<forall>p\<in>A. holds v p)"

lemma denote_connectives [simp]:
  "denote Bottom = {}"
  "denote (Neg p) = -denote p"
  "denote (Conj p q) = denote p \<inter> denote q"
  "denote (Disj p q) = denote p \<union> denote q"
  by (auto simp: denote_def)

lemma models_translate:
  "models (translate A) = {v. \<forall>p\<in>A. holds v p}"
  by (auto simp: models_def translate_def denote_def)

theorem consequence_connection:
  "p \<in> consequence A \<longleftrightarrow> denote p \<in> Cn (translate A)"
  by (auto simp: consequence_def Cn_def models_translate denote_def)
theorem satisfiable_connection:
  "satisfiable A = sat (translate A)"
  by (auto simp: satisfiable_def sat_def models_translate)

text \<open>Propositional triggering tests whether the input entails a norm's
body. Its semantic counterpart tests membership of the body's denotation
in the deductive closure of the translated input. Distinct syntactic norms
may have the same denotation.\<close>

definition prop_B1 where
  "prop_B1 N A = snd ` {n\<in>N. fst n \<in> consequence A}"

theorem prop_B1_connection:
  "translate (prop_B1 N A) = B1 (translate_norms N) (translate A)"
  by (force simp: translate_def prop_B1_def B1_def heads_def triggered_def
      translate_norms_def consequence_connection image_iff split: prod.splits)

theorem prop_B1_correct:
  "consequence (prop_B1 N A) =
    {p. denote p \<in> out1 (translate_norms N) (translate A)}"
  by (auto simp: consequence_connection prop_B1_connection B1_correct)

section \<open>Full expressiveness over a finite enumerated vocabulary\<close>

fun conjunction :: "'a pformula list \<Rightarrow> 'a pformula" where
  "conjunction [] = Neg Bottom"
| "conjunction (p # ps) = Conj p (conjunction ps)"
fun disjunction :: "'a pformula list \<Rightarrow> 'a pformula" where
  "disjunction [] = Bottom"
| "disjunction (p # ps) = Disj p (disjunction ps)"
lemma holds_conjunction [simp]:
  "holds v (conjunction ps) \<longleftrightarrow> (\<forall>p\<in>set ps. holds v p)"
  by (induction ps) auto
lemma holds_disjunction [simp]:
  "holds v (disjunction ps) \<longleftrightarrow> (\<exists>p\<in>set ps. holds v p)"
  by (induction ps) auto

definition minterm :: "('a::enum \<Rightarrow> bool) \<Rightarrow> 'a pformula" where
  "minterm v = conjunction (map (\<lambda>a. if v a then Atom a else Neg (Atom a)) Enum.enum)"
lemma holds_minterm [simp]: "holds w (minterm v) \<longleftrightarrow> w = v"
  unfolding minterm_def
  by (simp only: holds_conjunction set_map ball_simps(9))
     (auto simp: Enum.enum_UNIV fun_eq_iff)

definition reify :: "('a::enum \<Rightarrow> bool) form \<Rightarrow> 'a pformula" where
  "reify p = disjunction (map minterm (filter (\<lambda>v. v \<in> p) Enum.enum))"

theorem denote_reify [simp]: "denote (reify p) = p"
  by (auto simp: denote_def reify_def Enum.enum_UNIV)
theorem denote_surjective: "surj (denote :: 'a::enum pformula \<Rightarrow> ('a \<Rightarrow> bool) form)"
  by (rule surjI[of _ reify]) simp

theorem consequence_translation:
  "translate (consequence A) = Cn (translate (A :: 'a::enum pformula set))"
proof (rule set_eqI)
  fix p
  show "p \<in> translate (consequence A) \<longleftrightarrow> p \<in> Cn (translate A)"
    using consequence_connection[of _ A] denote_reify[of p]
    unfolding translate_def by (metis image_iff)
qed

section \<open>Finite support of formulas over arbitrary atom types\<close>

fun formula_atoms :: "'a pformula \<Rightarrow> 'a list" where
  "formula_atoms (Atom a) = [a]"
| "formula_atoms Bottom = []"
| "formula_atoms (Neg p) = formula_atoms p"
| "formula_atoms (Conj p q) = formula_atoms p @ formula_atoms q"
| "formula_atoms (Disj p q) = formula_atoms p @ formula_atoms q"

lemma holds_local:
  assumes "\<And>a. a \<in> set (formula_atoms p) \<Longrightarrow> v a = w a"
  shows "holds v p = holds w p"
  using assms by (induction p) auto

definition support_atoms :: "'a pformula list \<Rightarrow> 'a list" where
  "support_atoms ps = remdups (concat (map formula_atoms ps))"
lemma support_atoms_set:
  "set (support_atoms ps) = (\<Union>p\<in>set ps. set (formula_atoms p))"
  by (auto simp: support_atoms_def)
lemma support_atoms_distinct: "distinct (support_atoms ps)"
  by (simp add: support_atoms_def)
lemma holds_support:
  assumes agree: "\<And>a. a \<in> set (support_atoms ps) \<Longrightarrow> v a = w a"
    and p: "p \<in> set ps"
  shows "holds v p = holds w p"
  by (rule holds_local) (use agree p in \<open>auto simp: support_atoms_set\<close>)

fun support_valuations :: "'a list \<Rightarrow> ('a \<Rightarrow> bool) list" where
  "support_valuations [] = [(\<lambda>_. False)]"
| "support_valuations (a # ats) =
    map (\<lambda>v. v(a := False)) (support_valuations ats) @
    map (\<lambda>v. v(a := True)) (support_valuations ats)"

lemma support_valuations_complete:
  "\<exists>w\<in>set (support_valuations ats). \<forall>a\<in>set ats. w a = v a"
proof (induction ats)
  case Nil
  show ?case by simp
next
  case (Cons a ats)
  obtain w where w: "w \<in> set (support_valuations ats)" "\<forall>b\<in>set ats. w b = v b"
    using Cons.IH by blast
  have mem: "w(a := v a) \<in> set (support_valuations (a # ats))"
    using w(1) by (cases "v a") auto
  have agree: "\<forall>b\<in>set (a # ats). (w(a := v a)) b = v b"
    using w(2) by auto
  show ?case using mem agree by blast
qed

lemma support_valuations_default:
  "w \<in> set (support_valuations ats) \<Longrightarrow> a \<notin> set ats \<Longrightarrow> w a = False"
proof (induction ats arbitrary: w)
  case Nil
  thus ?case by simp
next
  case (Cons b ats)
  obtain v where v: "v \<in> set (support_valuations ats)"
    "w = v(b := False) \<or> w = v(b := True)"
    using Cons.prems(1) by auto
  have va: "v a = False"
    by (rule Cons.IH[OF v(1)]) (use Cons.prems(2) in auto)
  show ?case using va v(2) Cons.prems(2) by auto
qed
lemma support_valuations_length:
  "length (support_valuations ats) = 2 ^ length ats"
  by (induction ats) (simp_all add: power_Suc)

theorem support_model_extension:
  "\<exists>w\<in>set (support_valuations (support_atoms ps)).
    \<forall>p\<in>set ps. holds w p = holds v p"
proof -
  obtain w where w: "w \<in> set (support_valuations (support_atoms ps))"
    "\<forall>a\<in>set (support_atoms ps). w a = v a"
    using support_valuations_complete[of "support_atoms ps" v] by blast
  have "\<forall>p\<in>set ps. holds w p = holds v p"
    by (intro ballI, rule holds_support[where ps=ps]) (use w(2) in auto)
  thus ?thesis using w(1) by blast
qed

section \<open>A concrete truth-table solver\<close>

text \<open>For a finite enumerated atom type, truth_table tests whether some
valuation satisfies every formula. The theorem truth_table_correct justifies
using this test as an instance of the semantic SAT interface.\<close>

definition truth_table :: "('a::enum \<Rightarrow> bool) form set \<Rightarrow> bool" where
  "truth_table F = list_ex (\<lambda>v. \<forall>p\<in>F. v \<in> p) Enum.enum"
lemma truth_table_correct: "truth_table F = sat F"
  by (auto simp: truth_table_def list_ex_iff Enum.enum_UNIV sat_def models_def)

interpretation propositional_sat: sat_oracle "truth_table :: ('a::enum \<Rightarrow> bool) form set \<Rightarrow> bool"
  by standard (rule truth_table_correct)

text \<open>The executable solver prop_sat enumerates assignments to the atoms
occurring in the input list and assigns False to all other atoms. Formula
values depend only on the atoms they contain, so this suffices even for an
infinite atom type. For finite enumerated atom types, prop_sat_interface
relates the result to enumeration of all valuations.\<close>

definition prop_sat :: "'a pformula list \<Rightarrow> bool" where
  "prop_sat ps = list_ex (\<lambda>v. list_all (holds v) ps)
    (support_valuations (support_atoms ps))"
theorem prop_sat_correct:
  "prop_sat ps = satisfiable (set ps)"
proof
  assume "prop_sat ps"
  thus "satisfiable (set ps)"
    by (auto simp: prop_sat_def list_ex_iff list_all_iff satisfiable_def)
next
  assume "satisfiable (set ps)"
  then obtain v where v: "\<forall>p\<in>set ps. holds v p"
    by (auto simp: satisfiable_def)
  obtain w where w: "w \<in> set (support_valuations (support_atoms ps))"
    "\<forall>p\<in>set ps. holds w p = holds v p"
    using support_model_extension[of ps v] by blast
  show "prop_sat ps" using v w
    by (auto simp: prop_sat_def list_ex_iff list_all_iff)
qed
lemma prop_sat_interface:
  "prop_sat ps = truth_table (translate (set ps))"
  by (simp add: prop_sat_correct truth_table_correct satisfiable_connection)

section \<open>Transfer of all four I/O modes and throughput\<close>

text \<open>A propositional formula belongs to prop_output if its denotation
belongs to the semantic output for the chosen mode and throughput flag.
For a finite enumerated atom type, reify turns each element of the semantic
basis into a formula. The resulting prop_basis generates prop_output for
every finite norm set.\<close>

definition prop_output where
  "prop_output through mode N A = {p. denote p \<in>
    effective_output through mode (translate_norms N) (translate A)}"
definition prop_basis :: "bool \<Rightarrow> io_mode \<Rightarrow> ('a::enum pformula \<times> 'a pformula) set \<Rightarrow>
    'a pformula set \<Rightarrow> 'a pformula set" where
  "prop_basis through mode N A = reify ` effective_basis through mode (translate_norms N) (translate A)"

lemma translate_prop_basis:
  "translate (prop_basis through mode N A) =
    effective_basis through mode (translate_norms N) (translate A)"
  by (simp add: translate_def prop_basis_def image_image)

theorem prop_basis_correct:
  assumes "finite N"
  shows "consequence (prop_basis through mode N A) = prop_output through mode N A"
proof -
  have f: "finite (translate_norms N)" using assms by (simp add: translate_norms_def)
  show ?thesis
    by (auto simp: consequence_connection translate_prop_basis prop_output_def
        effective_basis_correct[OF f])
qed

theorem prop_basis_finite:
  assumes "finite N" "finite A"
  shows "finite (prop_basis through mode N A)"
  unfolding prop_basis_def
  by (intro finite_imageI effective_basis_finite)
     (use assms in \<open>auto simp: translate_norms_def translate_def\<close>)

theorem prop_decide_correct:
  assumes "finite N"
  shows "propositional_sat.decide through mode (translate_norms N) (translate A) (denote p)
    \<longleftrightarrow> p \<in> prop_output through mode N A"
  unfolding prop_output_def
  by (simp add: propositional_sat.decide_correct assms translate_norms_def)

text \<open>The regression checks that p entails the disjunction of p and q,
whereas p alone does not entail q.\<close>
lemma truth_table_examples:
  "\<not> prop_sat [Atom False, Neg (Disj (Atom False) (Atom True))]"
  "prop_sat [Atom False, Neg (Atom True)]"
  by code_simp+

end
