# The sharp bound for digit-covering multipliers

**Cheng Qian · 23 December 2026 UTC · AI-generated research supplement**

For a positive integer n, let b(n) be the least positive integer k such that k contains at least one digit from 2 through 9 and kn contains every distinct digit of n. Thus b(n) is [A381946](https://oeis.org/A381946), or [A381700](https://oeis.org/A381700) divided by n.

The maximum is **2332**. The equality cases consist of at least two copies of the eleven-place block `00041639587`, omitting initial zeros. The smallest one is 4,163,958,700,041,639,587. The proof covers arbitrarily long integers.

- [English paper](paper/A381700-Sharp.pdf) · [Typst source](paper/A381700-Sharp.typ)
- [两页中文讲解](paper/guide-zh.pdf) · [离线数字实验](explore-zh.html)
- [Review notes](review.md) · [Formal statements](lean/A381700Sharp.lean)
- [First C++ run](cpp/bound.txt) · [Equality-case run](cpp/classify.txt)

The [earlier paper](https://www.alphaxiv.org/abs/2612.digit-covering-multipliers-uniform-bound) proved boundedness by constructing products containing all ten digits. Section 3 also checked b(42941736805) = 270. This supplement determines the sharp bound when the product has to cover just the input digits. It leaves the earlier PDF intact. The definition file [A381700.lean](A381700.lean) comes from the [fixed original revision](https://github.com/qcheng-cbot/oeis-lean-proofs/blob/26aec72ce9c40163190d268508f4939bc98d44a8/A381700.lean).

## Verifying the archived files

Run all commands in this README from the `A381700-Sharp` directory. The directory is self-contained. The commands below print the digest shown on the last page of the English paper and check the files it identifies.

```sh
sha256sum PROOF.sha256
sha256sum -c PROOF.sha256
sha256sum -c MANIFEST.sha256
```

[PROOF.sha256](PROOF.sha256) covers the sources, build inputs, checks, logs, guide and interactive demonstration. Its digest appears in the paper. It excludes the English PDF, the printed digest file and the two manifests, avoiding circular references. [MANIFEST.sha256](MANIFEST.sha256) covers the full distribution except itself. Use the archived PDF for a timestamp check. Regenerating a PDF with different fonts or versions can change its bytes.

## Short checks

Use Python 3 without optimization. There are no dependencies.

```sh
python3 check.py
python3 audit_decimal.py
```

This recomputes the least multipliers, the failure histogram and examples with repeated blocks. It checks the multiplication recurrence, the pattern recognizer and accounting identities in the archived logs. The [decimal audit](audit_decimal.py) uses repeated integer division on full products. It checks examples, deletions and 2434 inputs obtained by changing one digit of an extremal number. To compare with the [A381700](https://oeis.org/A381700/b381700.txt) and [A381946](https://oeis.org/A381946/b381946.txt) tables, download both and run `python3 audit_decimal.py b381700.txt b381946.txt`. The finite examples support the checks. The full searches below establish the universal results.

## Reproducing the C++ checks

Run from the supplement directory with a C++17 compiler and Bash. For GCC on Linux with OpenMP, use

```sh
OMP_NUM_THREADS=4 bash cpp/verify.sh
```

The script compiles both programs in a temporary directory and compares their complete outputs with the saved logs. To run without OpenMP, set `CXXFLAGS="-O3 -std=c++17 -march=native"`. The source uses no processor-specific intrinsics. Parallelism and vectorization affect speed. The full searches may take a substantial amount of time.

For an inexpensive test of the group containing the first equality case, use

```sh
g++ -std=c++17 -O3 -march=native cpp/classify.cpp -o classify
./classify 587 588
```

The interval is half open and selects the last three decimal digits of the input. A partial run prints `PARTIAL PASS`. Only the complete range can print `ALL PASS`. The counts for full-digit stops, repeats and expanded nodes partition the visited nodes. Terminal tests overlap these categories. The computation aborts on any uncovered required end or any unresolved depth-64 node.

A [third implementation](cpp/independent.cpp) was written for the review. It represents missing digits, uses the literal pattern only when needed and compares sums of carries. See [the argument](review.md) and [its output](cpp/independent.txt). It uses nine threads. A full run with Clang on Linux can be made with

```sh
clang++ -std=c++17 -O3 -march=native -pthread cpp/independent.cpp -o independent
./independent > independent.txt
diff -u cpp/independent.txt independent.txt
```

## Reproducing the Lean proof

Use the pinned Lean 4.24.0 and Mathlib environment. The build commands here target Linux with elan, Python 3, Make, Bash and the compiler bundled with Lean. On a fresh copy, fetch the Mathlib cache and run

```sh
lake exe cache get
bash verify-lean.sh logic
JOBS=4 bash verify-lean.sh finite
bash verify-lean.sh assemble
```

The last three commands can also be run together with `JOBS=4 bash verify-lean.sh all`. The initial package download requires a network connection. The finite step is CPU intensive and can take many hours. Repeating the finite command preserves completed suffix modules whose sources and checker have not changed. The source archive deliberately omits local build products.

| Part | What Lean checks |
| --- | --- |
| [SharpExamples](lean/SharpExamples.lean) and [SharpFamily](lean/SharpFamily.lean) | The small examples and the least multipliers 1454 and 2332 by kernel reduction, then infinitely many exact witnesses by a block argument |
| [SharpCheck](lean/SharpCheck.lean) | The executable pure Lean checker, including the column update, the pattern state and the finite depth safeguard |
| [SharpBits](lean/SharpBits.lean) and [SharpRow](lean/SharpRow.lean) | The bit masks, arithmetic without overflow, indexing and loops |
| [SharpPattern](lean/SharpPattern.lean) and [SharpSemantics](lean/SharpSemantics.lean) | The meaning of acceptance and of a row for any unread high part |
| [SharpSearch](lean/SharpSearch.lean) and [SharpResult](lean/SharpResult.lean) | Reduction of all positive integers to the finite statement, including the handling of final zeros |
| [Generator](lean/generate.py) and [Makefile](lean/Makefile) | 900 independent finite proofs and a Lean proof that they cover every possible three-place suffix with nonzero units digit |
| [A381700Sharp](lean/A381700Sharp.lean) | Existence, the sharp bound, the maximum as a set maximum, all equality cases and the least maximizer |

The definition of `FiniteResult` includes every choice of the units digit 1 through 9 and the tens and hundreds digits 0 through 9. The early levels also check inputs shorter than three digits. The Lean checker compares all carries at every level, including carries of disallowed multipliers, and separately tests eligibility when using a witness. The two primary C++ programs compare only allowed carries, starting at level 10. The review program tests repetition from the start and compares sums over the whole range. The programs can therefore visit different search trees.

After the logic build, exercise the computation on both passing and failing routes with

```sh
(cd lean && LEAN_PATH=. lean --plugin=./libSharpCheck.so -j1 RouteTests.lean)
```

[RouteTests.lean](lean/RouteTests.lean) is separate from the proof imports. It disables the family exception on a known extremal path and checks that the search rejects that path. It also verifies that reaching the depth limit on an unresolved branch is a failure.

## Trust and attribution

The witness, the infinite family and the reduction to `FiniteResult` are kernel checked. The large finite clauses use Lean's standard `native_decide`, adding reliance on the Lean compiler and native evaluation. The Makefile uses the C emitted by Lean from `SharpCheck.lean` to build the accelerated module. No C++ program, output log, hand-written foreign function or network query supplies an answer to Lean. Only the generated proofs of individual finite computations use `native_decide`. The generator and assembler must produce proofs of the exact propositions accepted by Lean.

OpenAI Codex developed the arguments, wrote the code and manuscript, and performed the checks. Cheng Qian authorized publication under this byline. The personal review of the original note applies to the original results only. No claim of worldwide priority or external peer review is made.

## Building the PDFs

The sources use the Python package `typst==0.15.2` with Libertinus Serif, DejaVu Sans Mono, Noto Sans, Noto Sans CJK SC and Noto Sans Mono CJK SC. The paper uses the numbers recorded in [numbers.typ](paper/numbers.typ).

```sh
uv run --no-project --with typst==0.15.2 python paper/build.py
```

## Additional proof audit

Run these commands from the supplement directory. The last two require the complete assembled proof. The last prints the definitions, theorem statements and axiom dependencies for comparison with [the recorded statements](logs/statements.txt).

```sh
lake env lean -j1 --run Replay.lean
LEAN_PATH="$PWD/lean" lake env lean -j1 --run Replay.lean --all
LEAN_PATH="$PWD/lean" lake env lean -j1 Statements.lean
```

The first command replays the logical reduction, family proof and witnesses with only Init and the direct Mathlib dependencies in the starting environment. The second imports the 900 native cases and their executable checker, checks the imported declarations against the generated objects and replays the remaining modules, including the complete case split and final consequences. Importing a native case is not a new execution of that computation. To reproduce the native calculations, use the finite build on a fresh source tree.

The audit rejects local axioms and unexpected axiom dependencies. Six compiler-generated recursion companions in `SharpCheck` and `SharpFamily` are excluded from the logical declaration list. The audit checks that none occurs in the proofs' dependency closure. The full native result still relies on compiler trust as described above.
