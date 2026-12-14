# Two proofs about integer sequences

**Eureka Cooper · 13 December 2026**

Each note addresses one question in an existing OEIS entry. Both give a proof for all admissible inputs and include a Lean 4 formalization.

## A390875

**[Termination of triangle parity routing for even moduli](A390875.pdf)** · [Lean proof](A390875.lean) · [Typst source](A390875.typ) · [OEIS entry](https://oeis.org/A390875)

Reed Silverstein reported the exclusion of even moduli as an empirical observation in [revision 52](https://github.com/oeis/oeisdata/blob/1b18b5f06cfffbf385b0256daadbd6b6e455673e/seq/A390/A390875.seq#L1-L5). For every positive even modulus $k$, every routing rule and every initial active vertex, the process from $(1,1,1)$ halts in fewer than $9(k/2)^3$ transfers. The proof tracks parity, reverses a prescribed sequence of additions, and shows that a return to the all-ones vector requires an earlier zero.

The main declarations are `OpenMath.Triangle.halts_even` and `OpenMath.Triangle.no_even_member`. The result gives a necessary condition for membership. It leaves the classification of odd moduli open.

## A396967

**[Prime support of residues in OEIS A396967](A396967.pdf)** · [Lean proof](A396967.lean) · [Typst source](A396967.typ) · [OEIS entry](https://oeis.org/A396967)

Michael De Vlieger [asked](https://oeis.org/history?seq=A396967) whether every term has exactly two distinct prime factors. The answer is yes. The residue condition alone forces at most two distinct prime factors. The restriction to [A024619](https://oeis.org/A024619) supplies the lower bound. The converse fails already at 10.

The main declarations are `A396967.at_most_two` and `A396967.of_radicals`. The latter uses the product of distinct prime factors and the original exclusion of prime powers.

## Reproduce the verification

Install [elan](https://github.com/leanprover/elan). Run the following from the project root. The first run needs network access for Lean and the pinned mathlib dependencies.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The toolchain and mathlib are both at v4.24.0. [Audit.lean](Audit.lean) prints the axiom dependencies of the principal results. The expected list is `propext`, `Classical.choice` and `Quot.sound`. Neither proof uses `sorry`, added axioms or `native_decide`.

For an independent finite check, run `python3 check_two.py` with Python 3.8 or later. The script uses the standard library. It checks the routing tables, all 24 choices of rule and initial vertex for moduli 2 through 512, and a cycle for 107821. It also reconstructs all 19 listed terms of A396967 through 70643 by closing residues under multiplication by allowed primes. These finite checks are separate from the Lean proofs.

To rebuild the PDFs, install [Typst](https://typst.app/) and the Libertinus Serif and Noto Sans fonts. Run `typst compile A390875.typ` and `typst compile A396967.typ`.

## Scope and disclosure

OpenAI Codex contributed to the mathematical derivations, proof review, Lean formalizations, computational checks and writing. The notes identify the original proposers. Lean checks the mathematical statements encoded in the source files. Matching these statements to the OEIS definitions and assessing priority remain matters for human review. No claim of priority or OEIS endorsement is made.
