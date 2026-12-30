theory IO_IsaSAT_Procedures
  imports "IsaSAT.IsaSAT_CDCL_LLVM" "IsaSAT.IsaSAT_Restart_Simp_LLVM"
    "IsaSAT.IsaSAT_Initialisation_State_LLVM"
begin

text \<open>This session builds the LLVM refinements for conflict-driven clause
learning, restarts and initialization of the solver state. The full solver
refinement reuses these proofs when assembling the top-level procedure.\<close>

end
