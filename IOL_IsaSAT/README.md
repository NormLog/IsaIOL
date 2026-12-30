# IsaSAT proof sessions

These six Isabelle sessions connect the [IsaIOL core](../IOL/README.md)
to IsaSAT. They cover the translation of clauses, the correctness of
conclusive solver answers and the generation of LLVM code. The core session
`IO_Automation` builds independently.

## Choose a target

- **Check the SAT contract** with `IO_IsaSAT_Bridge`. This target uses the
  logical solver and the clause translation.
- **Regenerate the solver** with `IO_IsaSAT`. This target also builds the
  LLVM refinement and exports the solver and matching C header.
- **Run IsaSAT with IsaIOL** using the [runtime instructions](../IOL/backends/isasat/README.md).
  The default build uses the LLVM code supplied by IsaFoL.

## Session structure

[ROOT](ROOT) defines the sessions and their dependencies.

| Session | Purpose |
| --- | --- |
| [IO_IsaSAT_Syntax](input/IO_IsaSAT_Input.thy) | Converts numbered literals and clause lists to IsaSAT's multiset representation. The theorem `isasat_clauses_correct` proves that this preserves satisfiability. |
| [IO_IsaSAT_Logic](logic/IO_IsaSAT_Logic.thy) | Builds the logical solver on top of `Watched_Literals` and audits `IsaSAT_bounded_heur_model_if_sat`. |
| [IO_IsaSAT_Bridge](bridge/IO_IsaSAT_Bridge.thy) | Combines the translation and logical solver proofs to establish the core SAT contract. |
| [IO_IsaSAT_Procedures](procedures/IO_IsaSAT_Procedures.thy) | Builds the LLVM refinements for conflict-driven clause learning, restarts and initialization. |
| [IO_IsaSAT_Code](code/IO_IsaSAT_Code.thy) | Builds the full solver refinement and audits `IsaSAT_full_correctness`. |
| [IO_IsaSAT](IO_IsaSAT_Native.thy) | Checks the solver and interface theorems for proof-oracle dependencies and exports `isasat_restart.ll` and `isasat_restart.h` into `IOL/.deps/`. |

## Solver contract

The function `isasat_query` returns `None` for an out-of-range input or an
inconclusive solver answer. The theorem `isasat_query_correct` establishes
that every result `Some b` agrees with the satisfiability of the clauses.
For a deterministic implementation `solve`, the premise of
`isasat_engine_contract` requires that the result of `solve` on each input
be among the results allowed by `isasat_query`. The theorem then establishes
the [partial_cnf_backend](../IOL/IO_CNF.thy) contract. The core supplies the
verified reference procedure for the `None` case.

The native build also uses LLVM postprocessing, a C runtime, process
communication and the host toolchain. These components lie outside the
Isabelle proofs.

## Build

Run the commands below from `IOL/`. The proof sessions require Isabelle2026
and the matching Archive of Formal Proofs (AFP). Set `AFP_ROOT` to the directory
containing `thys/` if your AFP installation is outside `$HOME/AFP`.
The [backend guide](../IOL/backends/isasat/README.md#dependencies-and-build)
lists the native build tools, pinned repositories and compatibility patches.

To fetch the dependencies, check the proofs, export the solver and compile
both executables, run

```sh
backends/isasat/prepare.sh --verify
```

With the patched source trees available, the following command checks the
bridge and its prerequisites independently of the LLVM implementation and
native export sessions.

```sh
export ISAFOL="${IOL_ISAFOL_DIR:-$PWD/.deps/isafol}"
isabelle build -d . -d ../IOL_IsaSAT -d "${AFP_ROOT:-$HOME/AFP}/thys" \
  -d "${IOL_LLVM_DIR:-$PWD/.deps/isabelle-llvm}/thys" \
  -d "$ISAFOL/Weidenbach_Book" IO_IsaSAT_Bridge
```

The original theories and session definitions use the [MIT License](LICENSE).
IsaFoL, Isabelle/LLVM and their dependencies retain their upstream licenses.
