theory IO_IsaSAT_Native
  imports "IO_IsaSAT_Bridge.IO_IsaSAT_Bridge" "IsaSAT.IsaSAT_All_LLVM"
begin

ML \<open>
  val _ = if null (Thm_Deps.all_oracles @{thms IsaSAT_full_correctness isasat_engine_contract})
    then () else error "Native IsaSAT dependencies contain a proof oracle";
\<close>

section \<open>Exporting the IsaSAT solver as LLVM code and a C header\<close>

ML \<open>
  val _ = Isabelle_System.make_directory
    (Path.append (Resources.master_directory @{theory}) (Path.explode "../IOL/.deps"));
\<close>

experiment
begin
  lemmas [llvm_code] = llvm_version_def

  lemmas [llvm_inline] =
    unit_propagation_inner_loop_body_wl_fast_heur_code_def
    FOCUSED_MODE_def DEFAULT_INIT_PHASE_def STABLE_MODE_def
    find_unwatched_wl_st_heur_fast_code_def
    update_clause_wl_fast_code_def

lemmas [unfolded inline_direct_return_node_case, llvm_code] = units_since_last_GC_st_code_def[unfolded read_all_st_code_def]
lemmas [llvm_code del] = units_since_last_GC_st_code_def

export_llvm
    llvm_version is \<open>STRING_VERSION llvm_version()\<close>
    IsaSAT_code
    IsaSAT_wrapped
    IsaSAT_Profile_PROPAGATE is \<open>PROFILE_CST IsaSAT_Profile_PROPAGATE()\<close>
    IsaSAT_Profile_REDUCE is \<open>PROFILE_CST IsaSAT_Profile_REDUCE()\<close>
    IsaSAT_Profile_GC is \<open>PROFILE_CST IsaSAT_Profile_GC()\<close>
    IsaSAT_Profile_ANALYZE is \<open>PROFILE_CST IsaSAT_Profile_ANALYZE()\<close>
    IsaSAT_Profile_MINIMIZATION is \<open>PROFILE_CST IsaSAT_Profile_MINIMIZATION()\<close>
    IsaSAT_Profile_INITIALISATION is \<open>PROFILE_CST IsaSAT_Profile_INITIALISATION()\<close>
    IsaSAT_Profile_SUBSUMPTION is \<open>PROFILE_CST IsaSAT_Profile_SUBSUMPTION()\<close>
    IsaSAT_Profile_PURE_LITERAL is \<open>PROFILE_CST IsaSAT_Profile_PURE_LITERAL()\<close>
    IsaSAT_Profile_BINARY_SIMP is \<open>PROFILE_CST IsaSAT_Profile_BINARY_SIMP()\<close>
  defines \<open>
     typedef int8_t CBOOL;
     typedef int8_t PROFILE_CST;
     typedef struct {int64_t size; struct {int64_t used; uint32_t *clause;};} CLAUSE;
     typedef struct {int64_t num_clauses; CLAUSE *clauses;} CLAUSES;
     typedef int32_t* STRING_VERSION;
  \<close>
  file \<open>../IOL/.deps/isasat_restart.ll\<close>

end

end
