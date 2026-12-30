theory IO_Reference_Engine
  imports IO_Propositional
begin

section \<open>Executable list interface\<close>

text \<open>All runtime inputs and bases are lists of syntax trees. The vocabulary is
discovered from the finite input. No runtime operation uses reification or sets of worlds.
Duplicates and logically equivalent norms are permitted.\<close>

definition exec_entails :: "'a pformula list \<Rightarrow> 'a pformula \<Rightarrow> bool" where
  "exec_entails A p = (\<not> prop_sat (Neg p # A))"
lemma exec_entails_correct:
  "exec_entails A p \<longleftrightarrow> denote p \<in> Cn (translate (set A))"
  by (auto simp: exec_entails_def prop_sat_correct satisfiable_def
      Cn_def models_translate denote_def)

abbreviation norm_denotation where
  "norm_denotation n \<equiv> (denote (fst n), denote (snd n))"
lemma translate_norms_image:
  "translate_norms N = norm_denotation ` N"
  by (force simp: translate_norms_def image_iff split: prod.splits)
lemma translated_heads:
  "heads (translate_norms (set N)) = translate (set (map snd N))"
  by (auto simp: heads_def translate_norms_image translate_def image_image)
lemma translated_bodies:
  "fst ` translate_norms (set N) = translate (set (map fst N))"
  by (auto simp: translate_norms_image translate_def image_image)
lemma translate_union [simp]:
  "translate (A \<union> B) = translate A \<union> translate B"
  by (simp add: translate_def image_Un)
lemma translate_append [simp]:
  "translate (set (A @ B)) = translate (set A) \<union> translate (set B)"
  by (simp add: translate_def image_Un)
lemma denote_disjunction:
  "denote (disjunction ps) = \<Union>(translate (set ps))"
  by (auto simp: denote_def translate_def)

definition exec_trigger where
  "exec_trigger N A = filter (\<lambda>n. exec_entails A (fst n)) N"
definition exec_B1 where
  "exec_B1 N A = map snd (exec_trigger N A)"

lemma exec_trigger_correct:
  "translate_norms (set (exec_trigger N A)) = triggered (translate_norms (set N)) (translate (set A))"
  by (force simp: exec_trigger_def exec_entails_correct triggered_def
      translate_norms_image image_iff)
theorem exec_B1_correct:
  "translate (set (exec_B1 N A)) = B1 (translate_norms (set N)) (translate (set A))"
  by (simp only: exec_B1_def translated_heads[symmetric] exec_trigger_correct B1_def)

section \<open>Weak triggering by subset enumeration\<close>

fun sublists :: "'a list \<Rightarrow> 'a list list" where
  "sublists [] = [[]]"
| "sublists (x # xs) = sublists xs @ map ((#) x) (sublists xs)"
lemma sublists_sets: "set ` set (sublists xs) = Pow (set xs)"
proof (induction xs)
  case Nil
  show ?case by simp
next
  case (Cons a xs)
  have h: "set ` set (sublists (a # xs)) =
      (set ` set (sublists xs)) \<union> insert a ` (set ` set (sublists xs))"
    by (simp add: image_Un image_image comp_def)
  show ?case by (simp only: h Cons.IH Pow_insert set_simps)
qed
lemma sublists_translated:
  "translate_norms ` (set ` set (sublists N)) = Pow (translate_norms (set N))"
  unfolding sublists_sets translate_norms_image[abs_def]
  by (rule image_Pow_surj) simp

definition exec_weak where
  "exec_weak A S = (S \<noteq> [] \<and> exec_entails A (disjunction (map fst S)))"
lemma exec_weak_correct:
  "exec_weak A S \<longleftrightarrow> weak (translate (set A)) (translate_norms (set S))"
  by (simp add: exec_weak_def exec_entails_correct denote_disjunction
      translated_bodies weak_def translate_norms_image translate_def image_image)

definition exec_B2 where
  "exec_B2 N A = map (\<lambda>S. disjunction (map snd S)) (filter (exec_weak A) (sublists N))"

theorem exec_B2_correct:
  "translate (set (exec_B2 N A)) = B2 (translate_norms (set N)) (translate (set A))"
proof -
  have sub: "translate_norms (set S) \<subseteq> translate_norms (set N)"
    if "S \<in> set (sublists N)" for S
  proof -
    have "translate_norms (set S) \<in> translate_norms ` (set ` set (sublists N))"
      by (intro imageI that)
    thus ?thesis by (simp only: sublists_translated Pow_iff)
  qed
  have cover: "\<exists>S\<in>set (sublists N). translate_norms (set S) = M"
    if "M \<subseteq> translate_norms (set N)" for M
  proof -
    have "M \<in> translate_norms ` (set ` set (sublists N))"
      using that by (simp only: sublists_translated Pow_iff)
    thus ?thesis by (auto simp: image_iff)
  qed
  show ?thesis
  proof (rule set_eqI, rule iffI)
    fix p
    assume "p \<in> translate (set (exec_B2 N A))"
    then obtain S where s: "S \<in> set (sublists N)" "exec_weak A S"
      "p = denote (disjunction (map snd S))"
      by (auto simp: exec_B2_def translate_def)
    have p: "p = \<Union>(snd ` translate_norms (set S))"
      using s(3) by (simp add: denote_disjunction translated_heads[unfolded heads_def])
    have w: "weak (translate (set A)) (translate_norms (set S))"
      using s(2) by (simp only: exec_weak_correct)
    show "p \<in> B2 (translate_norms (set N)) (translate (set A))"
      unfolding B2_def
      by (rule CollectI, rule exI[of _ "translate_norms (set S)"])
         (simp only: sub[OF s(1)] w p)
  next
    fix p
    assume "p \<in> B2 (translate_norms (set N)) (translate (set A))"
    then obtain M where m: "M \<subseteq> translate_norms (set N)"
      "weak (translate (set A)) M" "p = \<Union>(snd ` M)"
      by (auto simp: B2_def)
    obtain S where s: "S \<in> set (sublists N)" "translate_norms (set S) = M"
      using cover[OF m(1)] by blast
    have w: "exec_weak A S" using m(2) by (simp only: exec_weak_correct s(2))
    have p: "p = denote (disjunction (map snd S))"
      unfolding m(3) s(2)[symmetric]
      by (simp add: denote_disjunction translated_heads[unfolded heads_def])
    have mem: "disjunction (map snd S) \<in> set (exec_B2 N A)"
      unfolding exec_B2_def using s(1) w by (force simp: image_iff)
    show "p \<in> translate (set (exec_B2 N A))"
      unfolding translate_def p by (rule imageI[OF mem])
  qed
qed

section \<open>Reusable saturation\<close>

text \<open>The loop for reusable output stops when the set of triggered norms
stabilizes. It compares bodies and heads by mutual entailment, so changes
of syntax alone cannot prevent the loop from detecting a fixed point.\<close>

definition exec_equiv where
  "exec_equiv p q = (exec_entails [p] q \<and> exec_entails [q] p)"
lemma exec_equiv_correct: "exec_equiv p q \<longleftrightarrow> denote p = denote q"
  by (auto simp: exec_equiv_def exec_entails_correct Cn_def models_def translate_def)

definition exec_norm_equiv where
  "exec_norm_equiv n m = (exec_equiv (fst n) (fst m) \<and> exec_equiv (snd n) (snd m))"
definition exec_same_norms where
  "exec_same_norms N M =
    (list_all (\<lambda>n. list_ex (exec_norm_equiv n) M) N \<and>
     list_all (\<lambda>m. list_ex (exec_norm_equiv m) N) M)"
lemma exec_norm_equiv_correct:
  "exec_norm_equiv n m \<longleftrightarrow> norm_denotation n = norm_denotation m"
  by (simp add: exec_norm_equiv_def exec_equiv_correct)
lemma list_same_image:
  "((\<forall>x\<in>set xs. \<exists>y\<in>set ys. f x = f y) \<and>
    (\<forall>y\<in>set ys. \<exists>x\<in>set xs. f y = f x)) \<longleftrightarrow> f ` set xs = f ` set ys"
  by blast
lemma exec_same_norms_correct:
  "exec_same_norms N M \<longleftrightarrow> translate_norms (set N) = translate_norms (set M)"
  unfolding exec_same_norms_def list_all_iff list_ex_iff
    exec_norm_equiv_correct translate_norms_image
  by (rule list_same_image)

definition exec_step where
  "exec_step N A S = exec_trigger N (A @ map snd S)"
lemma exec_step_correct:
  "translate_norms (set (exec_step N A S)) =
    step (translate_norms (set N)) (translate (set A)) (translate_norms (set S))"
  by (simp add: exec_step_def exec_trigger_correct step_def translated_heads)

definition exec_run3 where
  "exec_run3 N A = while_option (\<lambda>S. \<not> exec_same_norms (exec_step N A S) S)
    (exec_step N A) []"

theorem exec_run3_refines:
  "map_option (\<lambda>S. translate_norms (set S)) (exec_run3 N A) =
    run3 (translate_norms (set N)) (translate (set A))"
proof -
  have h: "map_option (\<lambda>S. translate_norms (set S)) (exec_run3 N A) =
    while_option
      (\<lambda>S. step (translate_norms (set N)) (translate (set A)) S \<noteq> S)
      (step (translate_norms (set N)) (translate (set A))) (translate_norms (set []))"
    unfolding exec_run3_def
    by (rule while_option_commute)
       (simp_all add: exec_same_norms_correct exec_step_correct)
  show ?thesis using h by (simp add: run3_def translate_norms_def)
qed

theorem exec_run3_terminates: "\<exists>S. exec_run3 N A = Some S"
proof -
  have f: "finite (translate_norms (set N))" by (simp add: translate_norms_def)
  obtain T where "run3 (translate_norms (set N)) (translate (set A)) = Some T"
    using run3_terminates[OF f] by blast
  thus ?thesis using exec_run3_refines[of N A] by (cases "exec_run3 N A") auto
qed

definition exec_B3 where
  "exec_B3 N A = map snd (the (exec_run3 N A))"
theorem exec_B3_correct:
  "translate (set (exec_B3 N A)) = B3 (translate_norms (set N)) (translate (set A))"
proof -
  obtain S where s: "exec_run3 N A = Some S" using exec_run3_terminates by blast
  have r: "run3 (translate_norms (set N)) (translate (set A)) = Some (translate_norms (set S))"
    using exec_run3_refines[of N A] s by simp
  show ?thesis by (simp add: exec_B3_def s B3_def r translated_heads)
qed

section \<open>Materialization and uniform membership queries\<close>

definition exec_material where
  "exec_material N = map (\<lambda>n. Disj (Neg (fst n)) (snd n)) N"
lemma exec_material_correct:
  "translate (set (exec_material N)) = material (translate_norms (set N))"
  by (auto simp: exec_material_def translate_def material_def translate_norms_image image_image)

fun exec_basis where
  "exec_basis Simple N A = exec_B1 N A"
| "exec_basis Basic N A = exec_B2 N A"
| "exec_basis Reusable N A = exec_B3 N A"
| "exec_basis Basic_Reusable N A = exec_B2 N (A @ exec_material N)"

theorem exec_basis_correct:
  "translate (set (exec_basis mode N A)) = basis mode (translate_norms (set N)) (translate (set A))"
  by (cases mode) (simp_all add: exec_B1_correct exec_B2_correct exec_B3_correct
      exec_material_correct B4_def)

fun exec_throughput_basis where
  "exec_throughput_basis Simple N A = A @ exec_B1 N A"
| "exec_throughput_basis Basic N A = A @ exec_material N"
| "exec_throughput_basis Reusable N A = A @ exec_B3 N A"
| "exec_throughput_basis Basic_Reusable N A = A @ exec_material N"
definition exec_effective_basis where
  "exec_effective_basis through mode N A =
    (if through then exec_throughput_basis mode N A else exec_basis mode N A)"

theorem exec_effective_basis_correct:
  "translate (set (exec_effective_basis through mode N A)) =
    effective_basis through mode (translate_norms (set N)) (translate (set A))"
  by (cases through; cases mode)
    (simp_all add: exec_effective_basis_def effective_basis_def exec_basis_correct
      exec_B1_correct exec_B2_correct exec_B3_correct exec_material_correct B4_def)

definition exec_decide where
  "exec_decide through mode N A p = exec_entails (exec_effective_basis through mode N A) p"

theorem exec_decide_correct:
  "exec_decide through mode N A p \<longleftrightarrow>
    denote p \<in> effective_output through mode (translate_norms (set N)) (translate (set A))"
proof -
  have f: "finite (translate_norms (set N))" by (simp add: translate_norms_def)
  show ?thesis
    by (simp add: exec_decide_def exec_entails_correct exec_effective_basis_correct
        effective_basis_correct[OF f])
qed

section \<open>Executable selection of maximal feasible norm sets\<close>

definition exec_prune where
  "exec_prune n N = filter (\<lambda>m. \<not> exec_norm_equiv n m) N"
lemma exec_prune_correct:
  "translate_norms (set (exec_prune n N)) = translate_norms (set N) - {norm_denotation n}"
  by (force simp: exec_prune_def exec_norm_equiv_correct translate_norms_image image_iff)

definition exec_norm_subset where
  "exec_norm_subset N M = list_all (\<lambda>n. list_ex (exec_norm_equiv n) M) N"
lemma list_image_subset:
  "(\<forall>x\<in>set xs. \<exists>y\<in>set ys. f x = f y) \<longleftrightarrow> f ` set xs \<subseteq> f ` set ys"
  by blast
lemma exec_norm_subset_correct:
  "exec_norm_subset N M \<longleftrightarrow> translate_norms (set N) \<subseteq> translate_norms (set M)"
  unfolding exec_norm_subset_def list_all_iff list_ex_iff
    exec_norm_equiv_correct translate_norms_image
  by (rule list_image_subset)

fun exec_descend where
  "exec_descend 0 ok N = (if ok N then [N] else [])"
| "exec_descend (Suc k) ok N = (if ok N then [N]
    else concat (map (\<lambda>n. exec_descend k ok (exec_prune n N)) N))"
definition family_translation where
  "family_translation F = (\<lambda>M. translate_norms (set M)) ` set F"
lemma family_concat:
  "family_translation (concat F) = \<Union>(family_translation ` set F)"
  by (auto simp: family_translation_def)


lemma exec_descend_refines:
  assumes bridge: "\<And>M. ok M = semok (translate_norms (set M))"
  shows "family_translation (exec_descend k ok N) = descend k semok (translate_norms (set N))"
proof (induction k arbitrary: N)
  case 0
  show ?case by (simp add: bridge family_translation_def)
next
  case (Suc k)
  show ?case
  proof (cases "ok N")
    case True
    thus ?thesis by (simp add: bridge family_translation_def)
  next
    case False
    have f: "\<not> semok (translate_norms (set N))" using False bridge by simp
    show ?thesis
      unfolding exec_descend.simps if_not_P[OF False] family_concat set_map image_image
      Suc.IH exec_prune_correct descend_Suc_image if_not_P[OF f]
      by (simp add: setcompr_eq_image translate_norms_image image_image)
  qed
qed

definition exec_maximals where
  "exec_maximals F = filter (\<lambda>M. \<not> list_ex
    (\<lambda>K. exec_norm_subset M K \<and> \<not> exec_norm_subset K M) F) F"
lemma exec_maximals_refines:
  "family_translation (exec_maximals F) = maximals (family_translation F)"
  by (force simp: family_translation_def exec_maximals_def exec_norm_subset_correct
      list_ex_iff maximals_def image_iff)

definition exec_consistent where
  "exec_consistent through mode A C N = prop_sat (exec_effective_basis through mode N A @ C)"
lemma exec_consistent_correct:
  "exec_consistent through mode A C N =
    sat (effective_output through mode (translate_norms (set N)) (translate (set A)) \<union> translate (set C))"
proof -
  have f: "finite (translate_norms (set N))" by (simp add: translate_norms_def)
  show ?thesis
    unfolding exec_consistent_def prop_sat_correct satisfiable_connection
    using sat_Cn_union[of "effective_basis through mode (translate_norms (set N)) (translate (set A))" "translate (set C)"]
    by (simp add: exec_effective_basis_correct effective_basis_correct[OF f])
qed

definition exec_family where
  "exec_family through mode N A C = exec_maximals
    (exec_descend (length N) (exec_consistent through mode A C) N)"

theorem exec_family_correct:
  "family_translation (exec_family through mode N A C) =
    maxfamily (effective_output through mode) (translate_norms (set N)) (translate (set A)) (translate (set C))"
proof -
  have f: "finite (translate_norms (set N))" by (simp add: translate_norms_def)
  have bound: "card (translate_norms (set N)) \<le> length N"
    unfolding translate_norms_image
    by (rule order_trans[OF card_image_le[OF finite_set] card_length])
  have descent: "family_translation
      (exec_descend (length N) (exec_consistent through mode A C) N) =
    descend (length N)
      (\<lambda>M. sat (effective_output through mode M (translate (set A)) \<union> translate (set C)))
      (translate_norms (set N))"
    by (rule exec_descend_refines) (rule exec_consistent_correct)
  show ?thesis
    unfolding exec_family_def exec_maximals_refines descent maxfamily_def
    by (rule maximals_descend_correct[OF f bound])
qed

definition exec_credulous where
  "exec_credulous through mode N A C p = list_ex
    (\<lambda>M. exec_decide through mode M A p) (exec_family through mode N A C)"
definition exec_skeptical where
  "exec_skeptical through mode N A C p = list_all
    (\<lambda>M. exec_decide through mode M A p) (exec_family through mode N A C)"

theorem exec_credulous_correct:
  "exec_credulous through mode N A C p \<longleftrightarrow>
    denote p \<in> credulous (effective_output through mode)
      (maxfamily (effective_output through mode) (translate_norms (set N))
        (translate (set A)) (translate (set C))) (translate (set A))"
proof -
  have "exec_credulous through mode N A C p \<longleftrightarrow>
    denote p \<in> credulous (effective_output through mode)
      (family_translation (exec_family through mode N A C)) (translate (set A))"
    by (auto simp: exec_credulous_def list_ex_iff exec_decide_correct credulous_def family_translation_def)
  thus ?thesis by (simp only: exec_family_correct)
qed

theorem exec_skeptical_correct:
  "exec_skeptical through mode N A C p \<longleftrightarrow>
    denote p \<in> skeptical (effective_output through mode)
      (maxfamily (effective_output through mode) (translate_norms (set N))
        (translate (set A)) (translate (set C))) (translate (set A))"
proof -
  have "exec_skeptical through mode N A C p \<longleftrightarrow>
    denote p \<in> skeptical (effective_output through mode)
      (family_translation (exec_family through mode N A C)) (translate (set A))"
    by (auto simp: exec_skeptical_def list_all_iff exec_decide_correct skeptical_def family_translation_def)
  thus ?thesis by (simp only: exec_family_correct)
qed

section \<open>Executable regression examples\<close>

lemma executable_examples:
  "\<not> exec_decide False Simple [(Atom False, Atom True), (Atom True, Bottom)] [Atom False] Bottom"
  "exec_decide False Reusable [(Atom False, Atom True), (Atom True, Bottom)] [Atom False] Bottom"
  "\<not> exec_decide False Simple [(Atom False, Atom True), (Neg (Atom False), Atom True)] [] (Atom True)"
  "exec_decide False Basic [(Atom False, Atom True), (Neg (Atom False), Atom True)] [] (Atom True)"
  "exec_decide False Basic_Reusable [(Atom False, Atom True), (Atom True, Bottom)] [Atom False] Bottom"
  "\<not> exec_decide False Simple ([] :: (bool pformula \<times> bool pformula) list) [Atom False] (Atom False)"
  "exec_decide True Simple ([] :: (bool pformula \<times> bool pformula) list) [Atom False] (Atom False)"
  by code_simp+

text \<open>The exported functions with suffix _bool use False and True as
the two atom names. These specializations supply the equality operation
for atoms internally. The generic functions also accept other atom types
with executable equality.\<close>

definition exec_decide_bool :: "bool \<Rightarrow> io_mode \<Rightarrow>
    (bool pformula \<times> bool pformula) list \<Rightarrow> bool pformula list \<Rightarrow> bool pformula \<Rightarrow> bool" where
  "exec_decide_bool = exec_decide"


definition exec_family_bool :: "bool \<Rightarrow> io_mode \<Rightarrow>
    (bool pformula \<times> bool pformula) list \<Rightarrow> bool pformula list \<Rightarrow>
    bool pformula list \<Rightarrow> (bool pformula \<times> bool pformula) list list" where
  "exec_family_bool = exec_family"
definition exec_credulous_bool :: "bool \<Rightarrow> io_mode \<Rightarrow>
    (bool pformula \<times> bool pformula) list \<Rightarrow> bool pformula list \<Rightarrow>
    bool pformula list \<Rightarrow> bool pformula \<Rightarrow> bool" where
  "exec_credulous_bool = exec_credulous"
definition exec_skeptical_bool :: "bool \<Rightarrow> io_mode \<Rightarrow>
    (bool pformula \<times> bool pformula) list \<Rightarrow> bool pformula list \<Rightarrow>
    bool pformula list \<Rightarrow> bool pformula \<Rightarrow> bool" where
  "exec_skeptical_bool = exec_skeptical"

export_code exec_decide exec_effective_basis exec_decide_bool
  exec_family exec_credulous exec_skeptical exec_family_bool exec_credulous_bool exec_skeptical_bool
  Atom Bottom Neg Conj Disj Simple Basic Reusable Basic_Reusable
  in SML module_name IO_Engine file_prefix "io_engine"
export_code exec_decide_bool exec_family_bool exec_credulous_bool exec_skeptical_bool checking SML

end
