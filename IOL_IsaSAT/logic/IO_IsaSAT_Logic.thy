theory IO_IsaSAT_Logic
  imports "IsaSAT.IsaSAT"
begin

text \<open>This session builds the logical IsaSAT solver and checks that
IsaSAT_bounded_heur_model_if_sat has no proof-oracle dependencies. The
theorem specifies conclusive answers on inputs within the solver's bounds.
The I/O interface proof and the LLVM refinement share this session.\<close>
ML \<open>
  val _ = if null (Thm_Deps.all_oracles @{thms IsaSAT_bounded_heur_model_if_sat})
    then () else error "IsaSAT logical correctness depends on a proof oracle";
\<close>

end
