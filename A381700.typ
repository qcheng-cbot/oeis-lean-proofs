#import "style14.typ": *
#show: body => paper("Digit-covering multipliers in OEIS A381700",body,full-title:"A uniform bound for digit-covering multipliers")
#let entry="https://oeis.org/A381700"
#let quotient="https://oeis.org/A381946"
#let pandigital="https://oeis.org/A061604"
#title[A uniform bound for digit-covering multipliers]
#abstract[For each positive integer $n$, we construct a multiplier $k$ with a decimal digit greater than 1 such that $k n$ contains all ten decimal digits. Our construction gives $k <= 10 thin 234 thin 567 thin 890$ independently of $n$. This answers a question of Charles R Greathouse IV about OEIS A381700. We also correct a numerical example and extend the construction to prescribed leading digits and congruence conditions in any base.]
#small[*Keywords*   Decimal digits, pandigital multiples, OEIS A381700, OEIS A381946.]

= 1. The question
Let $D(x)$ be the set of digits in the usual decimal expansion of a positive integer $x$. Say that $k>0$ is *admissible* for $n>0$ if
$ D(n) subset.eq D(k n) quad "and" quad max D(k) > 1. $
Repeated digits count only once. For example, $11 dot 16 = 176$ contains both digits of 16, but 11 has no digit greater than 1. The multiplier $26$ qualifies since $26 dot 16 = 416$.

In OEIS A381700 #ref(entry)[[1]], $a(n)$ is the smallest product $k n$ with $k$ admissible. In April 2025 Greathouse asked whether $b(n)=a(n)/n$, the least admissible multiplier, is bounded. This quotient has its own entry, A381946 #ref(quotient)[[2]]. An earlier observation in A061604 #ref(pandigital)[[3]] gives infinitely many multiples containing all ten digits for each $n$. We seek a bound independent of $n$ that also respects the condition on $k$.

#result[*Theorem 1.* Every positive integer $n$ has a multiplier $1 <= k <= 10 thin 234 thin 567 thin 890$ with $max D(k)>1$ such that $k n$ contains every decimal digit. In particular, $b(n)$ exists and satisfies the same upper bound.]

= 2. Proof
Take $h=10^t$ with $t>=0$ least such that $h>=n$. Then $n<=h<10n$, including when $t=0$. Write $alpha=h/n$. For a positive integer $P$, the condition
$ P alpha <= k < (P+1)alpha #h(18pt) "(1)" $
is equivalent, after multiplication by $n$, to
$ P h <= k n < (P+1)h. $
Thus $floor((k n)/h)=P$. Dividing by $10^t$ and taking the integer part discards exactly $t$ trailing decimal places. Consequently, the digits of $P$ form a leading block of $k n$. We choose $P$ containing all ten digits and use the width $alpha$ of (1) to control the multiplier.

*Case 1. Suppose $1<=alpha<3$.* Set $P=1234567890$ and $k=ceil(P alpha)$. Since $k<P alpha+1$, (1) holds. We have $1234567890<=k<=3703703670$. Its first two digits form a number between 12 and 37, so at least one digit exceeds 1.

*Case 2. Suppose $3<=alpha<10$.* Set $P=1023456789$ and $m=ceil(P alpha)$. Now $m<=10P$. All three integers $m,m+1,m+2$ satisfy (1), since $m+2<P alpha+3$. If $m>10P-2$, take $k=10P$, which has a digit 2. Otherwise all three integers are at most $10P$ and at least one has units digit greater than 1. Indeed, if the units digit of $m$ is 0 or 1, then $m+2$ ends in 2 or 3. Choose a qualifying integer for $k$. This proves the theorem. $square$

== Example
Take $n=27$. Then $h=100$ and $alpha=100/27$, so Case 2 applies. Here $m=3790580700$ and the three candidate products are
$ 102345678900, quad 102345678927, quad 102345678954. $
All three retain the same ten leading digits. The last product corresponds to $k=m+2$, whose final digit is 2. Such a multiplier need not be minimal. For this input even $26 dot 27=702$ already contains both 2 and 7.

#pagebreak()
= 3. Two exact values
The comment in #ref(entry)[[1]] reports $b(42941736805)=5609$. A smaller admissible multiplier is visible in the identity
$ 270 dot 42941736805 = 11594268937350. $
The product contains every digit, including the final zero. In fact the multiplier 270 is least. A second input gives a larger verified value.

#align(center)[
#table(
 columns: (1.25fr, .7fr, 1.4fr),
 align: right,
 inset: (x:10pt, y:5pt),
 stroke: none,
 table.hline(stroke: .7pt+teal),
 table.header([$n$], [$b(n)$], [$n b(n)$]),
 table.hline(stroke: .35pt+slate),
 [42,941,736,805], [270], [11,594,268,937,350],
 [10,782,864,953], [1,112], [11,990,545,827,736],
 table.hline(stroke: .7pt+teal),
)]
For each row, the formal proof checks admissibility of the displayed multiplier and tests every smaller positive integer against both digit conditions. In particular,
$ 1112 <= max_(n>=1) b(n) <= 10 thin 234 thin 567 thin 890. $
The maximum exists since the possible values form a nonempty finite set of integers. Its exact value remains undetermined by these arguments. The lower bound here records only our two kernel checks. Greathouse reported a larger example, $b(1749023865)=1454$, in #ref("https://oeis.org/history/view?seq=A381700&v=44")[revision 44].

= 4. Prescribing a leading block in any base
The interval method also allows a residue class to be specified for $k$.

#result[*Theorem 2.* Let $r>=2$ and $n,P,q>=1$ be integers. For each integer $c$ with $0<=c<q$ there exist integers $k>=1$ and $t>=0$ such that
$ k < r q P+q, quad k equiv c mod q, quad floor((k n)/r^t)=P. $
Thus the base-$r$ digits of $P$ form a leading block of $k n$.]

*Proof.* Take $h=r^t$ to be the least nonnegative power of $r$ at least $q n$. Then $q n<=h<r q n$. Put $m=ceil(P h/n)$. Exactly one of the $q$ consecutive integers from $m$ through $m+q-1$ is congruent to $c$ modulo $q$. For this positive integer $k$ we have
$ (P h)/n <= k < (P h)/n +q <= ((P+1)h)/n. $
It follows that $floor(k n/h)=P$. The strict upper bound $h<r q n$ gives $k<r q P+q$. $square$

= 5. Verification
The accompanying file #raw("A381700.lean") uses Lean 4.24.0 and Mathlib. In namespace #raw("A381700"), #raw("pandigital_multiple") and #raw("bounded") prove Theorem 1 and its consequence for the least multiplier. Theorems #raw("example_270") and #raw("example_1112") check the table by kernel reduction. Theorem #raw("progression") proves Theorem 2.

= References
#small[
[1] A. Sada and M. F. Hasler. #ref(entry)[OEIS A381700] (2025). See the question by C. R. Greathouse IV, #ref("https://oeis.org/history/view?seq=A381700&v=40")[23 April 2025], updated 24 April. \
[2] M. F. Hasler and A. Sada. #ref(quotient)[OEIS A381946] (2025). The least admissible multiplier. \
[3] A. Murthy. #ref(pandigital)[OEIS A061604] (2001). Multiples containing all ten decimal digits.]

#block(above:7pt)[#small[*Contributions.* OpenAI Codex developed the mathematical arguments, wrote the manuscript, and generated the Lean proofs and computational checks. Cheng Qian reviewed and verified the original results and takes responsibility for this submission. #ref("https://github.com/qcheng-cbot/oeis-lean-proofs")[Source code and verification instructions].]]
