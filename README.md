# IsaIOL

IsaIOL formalizes input/output logic in Isabelle/HOL and provides a reasoning
engine generated from the formalization. Given a set of conditional norms and
input facts, the engine computes a finite basis for the output. You can use
that basis to answer several queries about the same output.

IsaIOL supports the four classical output operations (`out1`–`out4`) and their
throughput variants. With constraints, it can enumerate maximal feasible sets
of norms, select preferred alternatives and test whether a conclusion follows
from some or all of them. Distinct norm identifiers allow priorities to
distinguish sources that supply the same rule.

IsaIOL formalizes the SAT-based reasoning methods underlying the
[rio prover](https://github.com/leoprover/rio). The accompanying preprint
describes the formalization, the extracted engine and its evaluation.[^1]

For references to the IsaIOL software accompanying the preprint, please use
[![DOI](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.24987386-blue?style=flat&link=https%3A%2F%2Fzenodo.org%2Frecords%2F24987386)](https://zenodo.org/records/24987386)

## Repository layout

- **[IOL/](IOL/README.md)** contains the core session `IO_Automation`, six
  Standard ML exports and their tests. The core builds with Isabelle2026
  alone and includes a verified reference SAT procedure. The optional
  [IsaSAT adapters and build scripts](IOL/backends/isasat/README.md)
  connect the generated engine to a native solver.
- **[IOL_IsaSAT/](IOL_IsaSAT/README.md)** contains six optional Isabelle
  sessions for the proof of the IsaSAT interface and the generation of
  native solver code via Isabelle/LLVM.

## Try the engine

Run the following commands from the repository root. The supplied Standard
ML export runs directly with Poly/ML 5.9.2. If you have Isabelle2026 on Linux,
you can use its bundled Poly/ML by setting the path in your shell.

```sh
polyhome=$(isabelle getenv -b POLYML_HOME)
platform=$(isabelle getenv -b ISABELLE_PLATFORM64)
export PATH="$polyhome/$platform:$PATH"
```

With reusable output (`out3`), the first norm derives `q` from `p`. The
second norm can then use `q` to derive `r`. The following example tests
both `r` and its negation against the same basis.

```sh
poly --error-exit <<'ML'
use "IOL/generated/io_backend_engine.ML";
open IO_Backend_Engine;
val p = Atom "p" and q = Atom "q" and r = Atom "r";
val basis = backend_prepare_basis runtime_sat false Reusable
              [(p,q), (q,r)] [p];
val answers = map (backend_answer runtime_sat true [basis]) [r, Neg r];
ML
```

The expected result is `[true, false]`. The first flag disables throughput.
The second selects credulous membership in a family containing one basis.

## Check the proofs and exports

Build the core session with Isabelle2026 and compare the six Standard ML
exports with the files in [IOL/generated/](IOL/generated/).

```sh
isabelle build -D IOL
out=$(mktemp -d)
isabelle export -n -d IOL -p 2 -O "$out" -x '*:code/*.ML' IO_Automation
diff -qr IOL/generated "$out"
```

A successful comparison produces no output. The [core guide](IOL/README.md)
maps the theories to the exported modules and explains how to run their tests.

## Use IsaIOL in another Isabelle session

Choose the theory that supplies the definitions and theorems you need from
the [theory map](IOL/README.md#theory-map). For example, to inspect the
correctness theorem for answering queries from prepared alternatives, create
`example/ROOT` with these contents.

```isabelle
session IsaIOL_Example = HOL +
  sessions IO_Automation
  theories My_Reasoner
```

In `example/My_Reasoner.thy`, import the executable interface.

```isabelle
theory My_Reasoner
  imports "IO_Automation.IO_Backend_Engine"
begin

thm adaptive_answer_correct

end
```

Build the example with `isabelle build -d IOL -D example`. For a project
outside the repository, pass the path to `IOL/` after `-d` and the path
to your session directory after `-D`.

## Verification scope

The core proves the reasoning procedures correct under a satisfiability
contract. The reference procedure satisfies this contract. The optional
[IsaSAT proofs](IOL_IsaSAT/README.md) establish the contract for implementations
that refine the specified solver query, with reference fallback on inconclusive
answers. The handwritten ML/C process interface and host toolchain lie outside
the Isabelle proofs.

## License

The original contributions to IsaIOL are distributed under the [MIT License](LICENSE).
Third-party dependencies retain their respective licenses.

[^1]: A. Steen. Verified Automation of Input/Output Logics with Constraints and Norm Preferences. Preprint, 2026. [arXiv:2612.14040](https://arxiv.org/abs/2612.14040).
