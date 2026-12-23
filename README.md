# Proofs about integer sequences

**Cheng Qian · December 2026**

Four research notes address questions in existing OEIS entries. Lean 4 proofs now cover the main theorems in all four notes. A [formal supplement](PlanarProof.md) completes the geometric reduction for A401663. A [separate supplement for A381700](A381700-Sharp/) establishes the exact maximum of A381946. The four original papers and proofs are unchanged.

## A390875

**[Termination of triangle parity routing for even moduli](A390875.pdf)** · [Lean proof](A390875.lean) · [Typst source](A390875.typ) · [OEIS entry](https://oeis.org/A390875)

Reed Silverstein reported the exclusion of even moduli as an empirical observation in [revision 52](https://github.com/oeis/oeisdata/blob/1b18b5f06cfffbf385b0256daadbd6b6e455673e/seq/A390/A390875.seq#L1-L5). For every positive even modulus $k$, every routing rule and every initial active vertex, the process from $(1,1,1)$ halts in fewer than $9(k/2)^3$ transfers. The proof tracks parity, reverses a prescribed sequence of additions, and shows that a return to the all-ones vector requires an earlier zero.

The main declarations are `OpenMath.Triangle.halts_even` and `OpenMath.Triangle.no_even_member`. The result gives a necessary condition for membership. It leaves the classification of odd moduli open. [ExtraChecks](ExtraChecks.lean) verifies the receiver table, modulus-two behavior and the worked modulus-four example, including the first hit at step 10.

## A396967

**[Prime support of residues in OEIS A396967](A396967.pdf)** · [Lean proof](A396967.lean) · [Typst source](A396967.typ) · [OEIS entry](https://oeis.org/A396967)

Michael De Vlieger [asked](https://oeis.org/history?seq=A396967) whether every term has exactly two distinct prime factors. The answer is yes. The residue condition alone forces at most two distinct prime factors. The restriction to [A024619](https://oeis.org/A024619) supplies the lower bound. The converse fails already at 10.

The main declarations are `A396967.at_most_two` and `A396967.of_radicals`. The latter uses the product of distinct prime factors and the original exclusion of prime powers. [ExtraChecks](ExtraChecks.lean) verifies the test at 6 and explicit failures at 10, 30 and 60, including the counterexample to the converse.

## A381700

**[A uniform bound for digit-covering multipliers](A381700.pdf)** · [Lean proof](A381700.lean) · [Typst source](A381700.typ) · [OEIS entry](https://oeis.org/A381700)

Charles R Greathouse IV asked in [revision 40](https://oeis.org/history?seq=A381700&start=10) whether the least admissible multiplier [A381946](https://oeis.org/A381946) is bounded. For every positive integer $n$ there is a multiplier $k$ between 1 and 10,234,567,890 with a digit greater than one for which $kn$ contains all ten digits. The proof prescribes the leading digits of the product. A second theorem allows a prescribed leading block in any base and a congruence condition on the multiplier.

`A381700.bounded` proves the bound for the minimum. `example_270` and `example_1112` verify two exact values by kernel reduction. In particular, the example at 42,941,736,805 in [revision 47](https://github.com/oeis/oeisdata/blob/87449b184980b1d97b3afe6b232e8181181097a3/seq/A381/A381700.seq#L8) has least multiplier 270 under the published definition. The original note leaves the best constant open.

### The sharp bound · 23 December 2026

**[The sharp bound for digit-covering multipliers](A381700-Sharp/paper/A381700-Sharp.pdf)** · [Lean statements](A381700-Sharp/lean/A381700Sharp.lean) · [Reproduction instructions](A381700-Sharp/README.md) · [中文讲解](A381700-Sharp/paper/guide-zh.pdf)

The exact maximum of [A381946](https://oeis.org/A381946) is **2332**. The smallest maximizer is 4,163,958,700,041,639,587. All maximizers are obtained by repeating the block `00041639587` at least twice and omitting the initial zeros of the entire number. Here the product must contain the input digits. The earlier all-ten-digits construction has a stronger coverage requirement.

This supplement is a separate Lean project. The example, the family of maximizers and the reduction to a finite search are kernel checked. Its 900 finite computations use `native_decide`, so the universal bound and completeness of the classification also rely on Lean's compiler. C++ implementations separately check the search.

## A401663

**[Counting the regions of unit circles at integer angles](A401663.pdf)** · [Planar theorems](PlanarCounts.lean) · [Geometric supplement](PlanarProof.md) · [Typst source](A401663.typ) · [OEIS entry](https://oeis.org/A401663)

Scott R. Shannon described patterns in [revision 24](https://oeis.org/history/view?seq=A401663&v=24). For the unit circles centered at $(\cos i,\sin i)$ for $0\le i<n$, each bounded face has two, three or four sides. The paper gives an exact formula for each count. The digon count is odd, rises by zero or two, and has arbitrarily long runs of either behavior. It equals 333 from row 333 through row 688 inclusive, then becomes 335. The apparent rule involving 44 therefore fails.

[Polar](Polar.lean) treats disk membership and lifted angle coordinates. [Cells](Cells.lean) treats the connected angular cells and their boundary intervals. [Faces](Faces.lean) links the incidence tests to a finite table. [SideCount](SideCount.lean) proves counting identities. [Angles](Angles.lean) identifies maximal blocks and transitions for integer directions. [A401663](A401663.lean) proves the arithmetic results for the rotation, including the long-run theorem. Section 5 of the PDF distinguishes the first formalization from the supplement. The latter uses inversion to pass directly from actual bounded components to the angular count. [Plane](Plane.lean) defines faces and proves the sign classification. [Edge](Edge.lean) proves that each side is a full edge between intersection vertices. [PlanarCounts](PlanarCounts.lean) proves the formulas, step sizes and counterexample for these planar faces. [Borders](Borders.lean) handles the faces next to the exterior.

[Exterior](Exterior.lean) proves that the exterior is the unique unbounded component. [Intersections](Intersections.lean) proves that two distinct circles meet at the origin and the sum of their centers, and rules out a third circle at the latter point. [SmallRows](SmallRows.lean) verifies all six rows of the table in Figure 1 and the six events in Section 3.2.

## Reproduce the verification

Use [these commands](A381700-Sharp/README.md) for the sharp bound. The root commands below cover the original four notes.

Install [elan](https://github.com/leanprover/elan). Run the following from the project root. The first run needs network access for Lean and the pinned mathlib dependencies.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The toolchain and mathlib are both at v4.24.0. [Audit.lean](Audit.lean) prints the axiom dependencies of the principal results. The only expected axioms are `propext`, `Classical.choice` and `Quot.sound`. None of the four original projects uses `sorry`, added axioms or `native_decide`.

For a second pass with the same Lean kernel, run `lake env lean -j1 --run verification/Replay.lean` after building. This checks the compiled declarations of A390875, A396967 and A401663 in a new environment initialized with the external dependencies only. Append `--all` to include A381700. The [script](verification/Replay.lean) excludes a single compiler-generated execution helper and checks that no logical declaration depends on it. It still trusts Lean and the imported libraries.

For an independent finite check, run `python3 check_two.py` with Python 3.8 or later. The script uses the standard library. It checks the routing tables, all 24 choices of rule and initial vertex for moduli 2 through 512, and a cycle for 107821. It also reconstructs all 19 listed terms of A396967 through 70643 by closing residues under multiplication by allowed primes. These finite checks are separate from the Lean proofs.

The optional data files [b381700.txt](https://oeis.org/A381700/b381700.txt) and [b401663.txt](https://oeis.org/A401663/b401663.txt) can be passed to the respective scripts `python3 check_A381700.py` and `python3 check_A401663.py` as the first argument. They compare 3,500 decimal values and 594 planar counts. The latter check traces directed arcs using tangent order, independently of the angular formula. Use standard Python 3 without optimization.

To rebuild the PDFs, install [Typst](https://typst.app/) and the Libertinus Serif and Noto Sans fonts. Run `python3 figures.py` to regenerate the A401663 diagrams. Then run `typst compile` on any of the four A-numbered `.typ` files.

## Scope and disclosure

OpenAI Codex developed the mathematical arguments, Lean proofs and computational checks and drafted the notes. Codex also generated the formal supplement and additional checks. Cheng Qian reviewed and verified the original four results and takes responsibility for those submissions. Codex also developed and checked the later sharp-bound supplement. The earlier personal verification applies to the original results only. The notes identify the original proposers. Lean checks the mathematical statements encoded in the source files. Matching these statements to the OEIS definitions and assessing priority remain matters for human review. No claim of priority or OEIS endorsement is made.
