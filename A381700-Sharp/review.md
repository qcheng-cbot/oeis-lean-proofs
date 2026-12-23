# Review notes for the A381700 supplement

OpenAI Codex performed the checks below. These are internal checks. No independent human peer review is claimed.

## Prior work and scope

The question concerns the multiplier in [A381946](https://oeis.org/A381946), which is the quotient of [A381700](https://oeis.org/A381700) by its input. Greathouse’s question first appears in [revision 40](https://oeis.org/history?seq=A381700&start=10) and is preserved in [the archive of revision 43](https://github.com/oeis/oeisdata/blob/64fd192bbacf0f8c4954e4003c76943fe7f412c3/seq/A381/A381700.seq#L8). His example in [revision 44](https://oeis.org/history?seq=A381700) has least multiplier 1454. The comment in [revision 47](https://github.com/oeis/oeisdata/blob/87449b184980b1d97b3afe6b232e8181181097a3/seq/A381/A381700.seq#L8) gives 5609 at another input. That multiplier works. Section 3 of the [earlier note](https://www.alphaxiv.org/abs/2612.digit-covering-multipliers-uniform-bound) and the original Lean theorem `example_270` verify that the least multiplier is 270.

The earlier note constructs products containing all ten digits. Its upper bound answers boundedness. The new optimum is for the actual coverage requirement. The extremal example has no digit 2 in either the input or the product. In particular, 2332 cannot guarantee a product containing all ten digits for n = 1.

A search on 23 December 2026 of the entry histories, public web results and arXiv for both sequence numbers, the witness 4163958700041639587, the value 2332 and the English description did not locate an earlier determination of this optimum. Search coverage is limited and cannot establish priority.

## Potential counterexamples and failure modes

| Concern | Check |
| --- | --- |
| A multiplier composed only of 0 and 1 might slip through. | The original predicate demands a digit greater than 1. All 15 such forbidden positive multipliers below 2332 are excluded. The witness and smaller candidates are checked by Lean kernel reduction. |
| A smaller multiplier might work when repeated digits are ignored. | All implementations use sets of digits. The counts in the paper classify each allowed failure by its least missing digit, once. |
| A leading zero in a product might fabricate a successful witness. | At a nonzero leading input digit, the product has at least the input length. A zero final carry contributes no digits. For instance 102 times 6 is 612, which fails because it lacks zero. Lean checks this as `no_padding`. |
| A candidate shorter than the three-digit split could be omitted. | The initial columns include the end test at every nonzero digit. The C++ counters give exactly 9, 81 and 810 terminal tests in the first three levels for the direct run. Lean makes the route choice only after the terminal test. |
| The reduction for a trailing zero could fail at an equality case. | Multiplication by 333 covers all nonzero digits of the block. The extra final zero supplies the remaining digit. This is checked as `shifted_copy` for the entire family. |
| Removing a repeated portion might change the necessary input digits. | The two input digit sets must be identical and all relevant carries must coincide. The saved product digit sets may grow. A smaller input then suffices with the same multiplier. |
| Removing a portion could change membership of the family. | The classification proof also requires equal pattern states. `SharpPattern.lean` proves the equivalence with the explicit family. |
| An end at a repeated node might be missed. | Check the end before applying the repeat rule, which is only valid with a positive unread part. |
| An upper cutoff could silently discard a counterexample. | Hitting the unresolved depth limit aborts in C++ and returns false in Lean. A successful run has no unresolved leaves. |
| A full input or product could overflow. | The two main C++ programs have t ≤ 23319. The review program includes unused lanes up to k = 2431 and t ≤ 24309. Both bounds fit in 16 bits. Lean verifies the packed 32-bit column arithmetic against natural numbers. Python and JavaScript use arbitrary precision for the examples. |
| Verifiers might share the same implementation defect. | C++ uses arrays of carried integers and masks. The pure Lean implementation keeps one packed word per multiplier and tests more carry equalities. Lean proves its own reduction and never reads a C++ log. Python uses decimal strings and direct products for spot checks. |

## Additional review

The [decimal audit](audit_decimal.py) uses integer division on full products. It matched 3500 entries of [A381700](https://oeis.org/A381700/b381700.txt) and 79 entries of [A381946](https://oeis.org/A381946/b381946.txt). It changed each digit of the inputs with 2, 3, 4, 5 and 12 copies to each of the nine alternatives except a leading zero. All 2434 changed inputs had a smaller multiplier. These tests are finite spot checks.

The [review program](cpp/independent.cpp) conducts a separate full search for a number outside the family that needs more than 2331. It tries all nonzero units digits, saves the digits still missing from each product, and checks the literal repeated string whenever a candidate end has no multiplier. It uses two facts to replace the original program’s carry comparison and family automaton.

1. At cut j the suffix fraction is x = sⱼ / 10ʲ. The carries are floor(kx) for 1 ≤ k ≤ 2331. Each is nondecreasing in x, so equal sums at two cuts imply equality of every carry. The sum is below 2331² and fits the unsigned 32-bit type on the tested platform.
2. If the earlier suffix already disagrees with the periodic string, neither extension belongs to the family. Otherwise the program only deletes when both suffixes match, the earlier length is at least 19, and the lengths differ by a multiple of eleven. In that case appending any common higher digits gives the same membership decision.

The earlier end check still precedes any deletion. Only a nonzero new leading digit can end an input. Extra slots in the final arithmetic batch and excluded multipliers carry a permanent marker bit to prevent an invalid early success. The program terminates with an error on an unexpected end or an unresolved branch. Its [output](cpp/independent.txt) records 64,483,377,689 visits and 19,793,867 deletions, with maximum depth 44. The only exceptional ends encountered directly were the two-copy and three-copy inputs. The block argument proves all longer examples. The count of visits differs from the primary program because the deletion tests start at different depths and the literal prefix test uses a different sufficient condition.

### Negative controls

Changing the direct bound to 2331 in a temporary build and examining the group ending in 587 caused failure at 4163958700041639587. Changing the first expected pattern digit in the classifier also exposed that same input. Setting the unresolved depth limit to 9 produced an explicit error. The [Lean execution tests](lean/RouteTests.lean) independently check the effect of disabling the family exception, the depth limit, transitions at state 19, eligibility and the zero carry. No modified checker supplied any proof.

## Trust boundary

The proof of program soundness and the lower-bound witnesses require only the ordinary Lean logical axioms listed in the logs. The 900 finite clauses also trust Lean's native compiler and evaluation mechanism. The first kernel replay checks the deduction from the finite result. The complete audit imports the compiled native cases, checks their axiom dependencies and replays the case assembly and the remaining deductions. It does not rerun the native computations. To recompute them, start with fresh sources and run the finite build as described in the README.

The original full Lean calculation evaluated all 900 groups. For this publication check, the logical modules were rebuilt, every generated statement was compared with its original, and the 900 saved numerical proof objects were assembled again. The regenerated executable checker matched the original byte for byte. For an additional compiler check we recomputed groups 001, 587, 805 and 999 at a different optimization level. All four proof objects were byte-identical to the originals. The independent C++ review ran all nine units digits from scratch.

For a cross-check at the three-digit suffix 587, Clang 21.1.8 with undefined-behavior sanitization and GCC 15.2.0 with vectorization gave identical per-level counts for each of the two C++ programs. This comparison covers one suffix for each program. The GCC runs cover all suffixes.

The two principal C++ runs share most of their code. They establish different intermediate claims. The separate Lean implementation and the additional C++ review give two further whole-search checks. The end-to-end proof includes a generated case split over precisely 900 suffix groups. Their definitions, the connection between the finite statement and the original predicate, and the set of axiom dependencies are part of the review.
