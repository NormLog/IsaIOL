# IsaSAT runtime adapters

The [generated IsaIOL engine](../../generated/io_backend_engine.ML) accepts a
satisfiability function. This directory supplies two ways to implement it
with IsaSAT.

| Adapter | Executable | Lifetime |
| --- | --- | --- |
| [Persistent worker](IO_IsaSAT_Worker.ML) | `.deps/isasat-worker` | One process handles all SAT requests within a callback. |
| [Command-line adapter](IO_IsaSAT_Runtime.ML) with the [Poly/ML binding](IO_IsaSAT_Standalone.ML) | `.deps/isasat` | Each external SAT request starts a process and uses a temporary DIMACS file. |

Run all commands from `IOL/`. The [core guide](../../README.md) describes the
reasoning interface and the [proof guide](../../../IOL_IsaSAT/README.md)
describes the optional Isabelle sessions.

## Dependencies and build

Use a Linux system with Bash, Git and Clang with LLVM IR support. The
examples use Poly/ML 5.9.2. The worker tests also need Python 3.
[prepare.sh](prepare.sh) fetches the following pinned dependencies into
`.deps/` and compiles both executables.

| Dependency | Revision | Default directory |
| --- | --- | --- |
| [IsaFoL](https://github.com/IsaFoL/IsaFoL) | `1475076cea603c64d3dfe70c91014a5264e0479b` | `.deps/isafol` |
| [Isabelle/LLVM](https://github.com/lammich/isabelle_llvm) | `e42f478118988ff38676ff01215be26f3018f015` | `.deps/isabelle-llvm` |

For a runtime build using the LLVM code and header supplied by IsaFoL, run

```sh
backends/isasat/prepare.sh
```

To generate the LLVM code and header from the Isabelle definitions, use
`backends/isasat/prepare.sh --verify`. This also requires GNU Make,
Isabelle2026 and the matching [AFP installation](../../../IOL_IsaSAT/README.md#build).
The script builds the proof sessions and applies IsaFoL's `remove-print`
postprocessing before compilation.

The variables `IOL_ISAFOL_DIR` and `IOL_LLVM_DIR` select alternative checkout
directories. Use dedicated checkouts because the script checks out the
pinned revisions and applies [Isabelle proof compatibility changes](isabelle2026.patch)
and [C driver declarations](driver2026.patch) to IsaFoL. The script copies
the solver license to `.deps/isasat.LICENSE`.

To rebuild only the worker after preparing the sources, run

```sh
bash backends/isasat/build-worker.sh
```

[build-worker.sh](build-worker.sh) looks for the driver, LLVM file and header
in `.deps/` first and then in `.deps/native-pinned/`. Set
`IOL_ISASAT_NATIVE_DIR` to select a matching set explicitly and
`IOL_ISASAT_LLVM_RUNTIME` to select the runtime C file.

## Use the persistent worker

The following example builds one basis and checks two queries within one
worker process. The expected answers are `[true, false]`.

```sh
poly --error-exit <<'ML'
use "generated/io_backend_engine.ML";
use "backends/isasat/IO_IsaSAT_Worker.ML";
open IO_Backend_Engine;
val p = Atom "p" and q = Atom "q" and r = Atom "r";
val answers = IO_IsaSAT_Worker.with_query ".deps/isasat-worker"
  (fn sat =>
     let val basis = backend_prepare_basis sat false Reusable [(p,q),(q,r)] [p]
     in map (backend_answer sat true [basis]) [r, Neg r] end);
ML
```

The functions `decide`, `family`, `credulous` and `skeptical` each manage
one worker for the duration of a call. Use `with_query` to share a worker
across several engine calls. Each SAT request starts with fresh solver state.
A session handles requests sequentially and closes when its callback ends.

The default startup and per-request timeout is 30 seconds. To specify a
different limit, use `with_worker {binary = path, timeout = limit}` and
call `query` or `solve_cnf` on the session inside the callback. The timeout
has type `Time.time`. Use a separate worker for each concurrent client.

## Use the command-line adapter

The transport functor in [IO_IsaSAT_Runtime.ML](IO_IsaSAT_Runtime.ML)
takes a process runner and a cleanup function. The following example loads
the Poly/ML binding and derives `q` under simple output.

```sh
poly --error-exit <<'ML'
use "generated/io_backend_engine.ML";
use "backends/isasat/IO_IsaSAT_Runtime.ML";
use "backends/isasat/IO_IsaSAT_Standalone.ML";
open IO_Backend_Engine;
val p = Atom "p" and q = Atom "q";
val answer = IO_IsaSAT_Runtime.decide ".deps/isasat" false Simple [(p,q)] [p] q;
ML
```

## Solver responses and errors

[IO_CNF](../../IO_CNF.thy) encodes formulas as clauses and maps each internal
variable index `n` to DIMACS variable `n+1`. The adapters decide empty clause
sets and empty clauses directly. An `UNKNOWN` result or an unsupported
variable range triggers the reference procedure. A crash, inconsistent
status, malformed response or worker timeout raises an error.

The [worker](worker.c) sends `IOL-ISASAT 1` on startup. A request consists
of `SOLVE id variables clauses` followed by the specified number of
zero-terminated clauses. Request IDs must increase. The reply is
`RESULT id code`, with codes 10 for SAT, 20 for UNSAT and 0 for UNKNOWN.
The worker replies to `QUIT` with `BYE` and exits. The handwritten C and ML
code implementing this protocol lies outside the Isabelle proofs.

## Tests

With `poly` on the search path, run the command-line integration tests and
the worker tests after building both executables.

```sh
IOL_POLYML="$(command -v poly)" backends/isasat/smoke.sh
python3 backends/isasat/tests/test_worker.py --poly "$(command -v poly)"
```

[IsaSAT_Smoke.ML](../../IsaSAT_Smoke.ML) checks agreement with the reference
engine, including throughput, source preferences and fallback.
[test_worker.py](tests/test_worker.py) compares answers against independent
finite valuations and tests the protocol, timeouts and process cleanup.

For additional allocation checks, build a separate worker with a linker
supporting GNU `--wrap` and select it explicitly.

```sh
bash backends/isasat/build-worker.sh --check-allocations
python3 backends/isasat/tests/test_worker.py --poly "$(command -v poly)" \
  --worker .deps/isasat-worker-checked --count 10000
```
