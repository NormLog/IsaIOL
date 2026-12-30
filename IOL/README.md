# The IO_Automation session

[IO_Automation](ROOT) contains the semantics of propositional input/output
logic, correctness proofs for finite reasoning procedures and six Standard ML
exports. Isabelle2026 supplies the required HOL and HOL-Library theories.
See the [repository guide](../README.md) for the build commands, a first
query and an example of importing a theory into another session.

## Theory map

The [session entry point](IO_Audit.thy) imports `IO_Backend_Engine` and
checks the central theorems for dependencies on proof oracles. The following
graph shows the direct imports among the 15 local theories. Each arrow
points from an imported theory to the theory using it.

```mermaid
flowchart TD
  IO_Automation --> IO_Constrained --> IO_Certified
  IO_Certified --> IO_Preferred
  IO_Preferred --> IO_Source_Semantics --> IO_Norm_Identities
  IO_Preferred --> IO_Tier_Preference --> IO_Backend_Engine
  IO_Certified --> IO_Propositional --> IO_Reference_Engine --> IO_MUS
  IO_Preferred --> IO_MUS --> IO_Norm_Identities
  IO_Propositional --> IO_CNF --> IO_SAT_Refinement
  IO_Norm_Identities --> IO_SAT_Refinement --> IO_Backend_Engine
  IO_Norm_Identities --> IO_String_Interface --> IO_Backend_Engine
  IO_Backend_Engine --> IO_Audit
```

### Output and finite bases

[IO_Automation](IO_Automation.thy) represents a formula by the set of worlds
in which it holds. A norm pairs a body with a head. The four output operations
have independent semantic definitions and corresponding basis constructions.

| Output | ML mode | Basis construction without throughput |
| --- | --- | --- |
| `out1` | `Simple` | Collect the heads of norms whose bodies follow from the input. |
| `out2` | `Basic` | Form disjunctions of heads of weakly triggered norm sets. |
| `out3` | `Reusable` | Reuse detached heads until the triggered norms stabilize. |
| `out4` | `Basic_Reusable` | Apply the basic construction to the input extended by the material implications of the norms. |

[IO_Certified](IO_Certified.thy) combines the mode and throughput flag.
Throughput makes the input available in the output.
For finite norm sets, `effective_basis_correct` identifies the deductive
closure of the basis with the specified output. Finite input also guarantees
a finite basis with throughput. The locale `sat_oracle` states the
satisfiability contract at the semantic level.

### Constraints, preferences and named norms

[IO_Constrained](IO_Constrained.thy) selects inclusion-maximal subsets whose
outputs are consistent with the constraints. [IO_Preferred](IO_Preferred.thy)
retains the alternatives that no other candidate strictly dominates. A
credulous query must follow from at least one selected alternative, a
skeptical query from every selected alternative. For the empty family these
tests return `false` and `true`, respectively.

[IO_Source_Semantics](IO_Source_Semantics.thy) separates a norm's identifier
from its payload, the pair of body and head. A maximal feasible set contains
every identifier in the original system that shares a payload with one of
its members. This permits search over distinct payloads followed by recovery
of the full identifier sets before comparing alternatives.
[IO_Norm_Identities](IO_Norm_Identities.thy) implements reasoning on lists of
identifiers.

[IO_Tier_Preference](IO_Tier_Preference.thy) lifts tiers of identifiers to
a comparison of alternatives. Earlier tiers have higher priority. An unranked
identifier is comparable only with itself. An empty list of tiers retains
every maximal alternative. The theorem `tier_preferred_family_nonempty`
guarantees that at least one alternative survives whenever the maximal
family is nonempty.

### Executable reasoning

[IO_Propositional](IO_Propositional.thy) introduces formula syntax, its
semantics and a truth-table procedure over the atoms in the problem.
[IO_Reference_Engine](IO_Reference_Engine.thy) implements the basis and
selection algorithms on lists. [IO_MUS](IO_MUS.thy) uses tagged input
formulas and negated norm bodies to reconstruct weakly triggered sets from
minimal unsatisfiable subsets (MUSes). The enumerator considers subsets
and checks minimality by single-item deletion. For inconsistent input the
weak-trigger construction returns all norm heads.

[IO_CNF](IO_CNF.thy) proves a definitional CNF encoding and provides the
`partial_cnf_backend` locale. A conclusive answer must decide satisfiability
correctly. An inconclusive answer invokes the reference procedure.
[IO_SAT_Refinement](IO_SAT_Refinement.thy) proves the search and query
algorithms correct under the formula-level contract `formula_sat_backend`.
Truth-table evaluation can grow exponentially in the number of atoms.
Even with an external solver, subset enumeration can grow exponentially
in the number of norms or tagged formulas.

## Standard ML interface

For general use, load [io_backend_engine.ML](generated/io_backend_engine.ML).
It accepts string atom names and source identifiers. Pass `runtime_sat` as
the SAT function or use an [IsaSAT adapter](backends/isasat/README.md).

- `backend_decide` answers one ordinary query. For several queries, use
  `backend_prepare_basis` once and pass the resulting basis in a singleton
  list to `backend_answer`.
- `backend_adaptive_selected_ids` searches identifiers directly when all
  payloads are syntactically distinct. Otherwise it groups equal payloads,
  recovers the identifiers and applies the comparison to those identifiers.
  A custom comparison must depend only on the two sets of identifiers.
- `backend_prepare_selected` uses the returned search flag and family to
  prepare one basis per alternative. `backend_answer` takes `true` for
  credulous membership and `false` for skeptical membership.
  [IO_Backend_Engine](IO_Backend_Engine.thy) proves the family and query
  results in `adaptive_family_correct` and `adaptive_answer_correct`.

The following example uses two sources for the same unconditional norm and
a third source for its opposite. Run it from `IOL/` with Poly/ML 5.9.2.

```sh
poly --error-exit <<'ML'
use "generated/io_backend_engine.ML";
open IO_Backend_Engine;
val p = Atom "p";
fun payload "contrary" = (Neg Bottom, Neg p)
  | payload _ = (Neg Bottom, p);
val ids = ["source", "copy", "contrary"];
val prefer = backend_tier_preference [["source"], ["contrary"], ["copy"]];
val choice = backend_adaptive_selected_ids runtime_sat prefer payload
               false Simple ids [] [];
val bases = backend_prepare_selected runtime_sat payload false Simple [] choice;
val answers = map (backend_answer runtime_sat false bases) [p, Neg p];
ML
```

The selected alternative contains both `source` and `copy`. The higher rank
of `source` gives it priority over `contrary`. The skeptical answers are
`[true, false]`.

## Exports and tests

Edit the owning theory and [regenerate the exports](../README.md#check-the-proofs-and-exports)
when changing executable definitions. The generated modules are self-contained.

| Module | Owning theory | Interface |
| --- | --- | --- |
| [io_engine.ML](generated/io_engine.ML) | [IO_Reference_Engine](IO_Reference_Engine.thy) | List-based reference reasoning |
| [io_mus_engine.ML](generated/io_mus_engine.ML) | [IO_MUS](IO_MUS.thy) | MUS-based basis construction and queries |
| [io_preferred_engine.ML](generated/io_preferred_engine.ML) | [IO_MUS](IO_MUS.thy) | Preferred alternatives and queries |
| [io_runtime_engine.ML](generated/io_runtime_engine.ML) | [IO_String_Interface](IO_String_Interface.thy) | Reference reasoning with string names |
| [io_cnf_encoder.ML](generated/io_cnf_encoder.ML) | [IO_CNF](IO_CNF.thy) | Clause encoding and signed literals |
| [io_backend_engine.ML](generated/io_backend_engine.ML) | [IO_Backend_Engine](IO_Backend_Engine.thy) | SAT backend parameter, named norms and reusable bases |

Run the core tests from `IOL/`. The runtime vocabulary test uses
Isabelle's `Unsynchronized.ref` and runs in the Pure environment.

```sh
poly --script Engine_Smoke.ML
poly --script MUS_Smoke.ML
poly --script Preferred_Smoke.ML
poly --script Fiber_Smoke.ML
isabelle ML_process -l Pure -f Runtime_Smoke.ML
```

The [backend guide](backends/isasat/README.md#tests) covers
`IsaSAT_Smoke.ML` and the worker tests. See [LICENSE](LICENSE) for the MIT
license.
