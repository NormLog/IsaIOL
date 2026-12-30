theory IO_IsaSAT_Code
  imports "IsaSAT.IsaSAT_All_LLVM"
begin

text \<open>This session builds the complete LLVM refinement of IsaSAT and
checks that the solver correctness theorem IsaSAT_full_correctness has
no proof-oracle dependencies. The native export imports this refinement.\<close>
ML \<open>
  val _ = if null (Thm_Deps.all_oracles @{thms IsaSAT_full_correctness})
    then () else error "IsaSAT LLVM correctness depends on a proof oracle";
\<close>

end
