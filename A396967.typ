#import "style.typ": *
#show: body => paper("Prime support of residues in OEIS A396967",body)
#let source="https://oeis.org/A396967"
#let version="https://oeis.org/history?seq=A396967"
#let rad=math.op("rad")
#title[Prime support of residues in OEIS A396967]
#abstract[We prove that every integer in OEIS A396967 has exactly two distinct prime divisors. The defining restriction on residues can be transferred to smaller moduli after removing suitable factors. Applying this observation to powers of the two least prime divisors yields three simultaneous congruences. The sizes of their quotients force a contradiction. A formal proof in Lean 4 accompanies the argument.]
#small[*Keywords*   Prime divisors, radicals of integers, congruences, OEIS A396967.]

= 1. The residue condition
For a positive integer $s$, write $rad(s)$ for the product of the distinct prime divisors of $s$, with $rad(1)=1$. Call $s$ *supported on* $k$ if every prime divisor of $s$ divides $k$, equivalently $rad(s) divides k$. Write $omega(k)$ for the number of distinct prime divisors of $k$.

For $k>=2$, consider the following property $P(k)$. For every positive $s$ supported on $k$, let $r$ be the least nonnegative remainder of $s$ modulo $k$. Then
$ rad(k) divides.not r quad ==> quad r " is supported on " k. #h(14pt) "(1)" $
The antecedent excludes $r=0$, so no radical of zero is required. We may allow $s<k$, since in that case $r=s$ and the conclusion is automatic.

Michael De Vlieger #ref(source)[[1]] asks whether $omega(k)=2$ for all terms of A396967. Its definition restricts (1) to the non-prime-powers in #ref("https://oeis.org/A024619")[A024619], so each candidate already has at least two distinct prime divisors.

#result[*Theorem 1.* If $k>=2$ satisfies $P(k)$, then $omega(k)<=2$. In particular, every term of A396967 has exactly two distinct prime divisors.]

For $k=6$ the only allowed primes are 2 and 3. A supported $s$ is either 1 or divisible by at least one of them. In the latter case the remainder is also divisible by 2 or 3, hence lies in $\{0,2,3,4\}$. Zero is exempt and the other three remainders are supported. Thus $6$ is a term.

The integer $k=30$ violates (1). The number $s=81$ is supported on $30$. Its remainder $21$ misses the prime 2 and introduces the new prime 7. The proof constructs an obstruction for any $k$ with at least three prime divisors.

== 1.1. Passing to a divisor
*Lemma 2.* Suppose $P(k)$ and $k=L D$. Assume some prime $ell$ divides $D$ but does not divide $L$. If $t>0$ is supported on $k$ and coprime to $D$, then $t mod D$ is supported on $k$.

*Proof.* Set $r=t mod D$. Then $r$ is coprime to $D$ and positive. The remainder of $L t$ modulo $k$ is $L r$, and $ell$ does not divide $L r$. Since $L t$ is supported on $k$, (1) implies that $L r$ is supported on $k$. Hence so is $r$. $square$

*Example.* Take $k=60$, $D=10$, $L=6$, $ell=5$ and $t=27$. Since $27 mod 10=7$, the lemma would require the prime 7 to divide 60. The corresponding witness for the original modulus is $s=6 dot 27=162$. Its remainder 42 introduces 7 and misses 5.

#pagebreak()
= 2. Three first crossings
Assume by contradiction that $k$ has at least three distinct prime divisors. Let $p<q$ be the two least, and remove their full powers. Thus
$ k=p^A q^B M, quad A,B>=1, quad M>q, quad gcd(p q,M)=1. $
Every prime divisor of $M$ is larger than $q$. Lemma 2 applies to both $D=M$ and $D=q M$, since any prime divisor of $M$ is absent from the corresponding complementary factor.

When a product $t$ first reaches or exceeds a threshold $D$ by repeated multiplication by $p$, starting below $D$, it satisfies $D<=t<p D$. Write $t=h D+r$, where $1<=h<p$ and $0<=r<D$. If a prime $ell>=p$ divides $t$ and is coprime to $D$, it cannot divide $r$, since it would then divide $h$. We use this observation repeatedly.

== 2.1. The mixed product
Let $v>=1$ be least with $p^v q>=M$. Lemma 2 and coprimality show that the remainder modulo $M$ is supported on $k$ and has no prime divisor in common with $M$. The preceding observation also excludes $p,q$. No prime dividing $k$ can divide the remainder. The remainder must therefore be 1, and
$ p^v q=1+b M, quad 1<=b<p, quad p^v<M. #h(14pt) "(2)" $
The last bound follows from $p^v q<p M$ and $p<q$.

If $M>q^2$, we could likewise take the first $p^w q^2>=M$. Its remainder would also be 1, and $p^w q<M$. Cancelling $q$ in the congruence $p^v q equiv p^w q^2 mod M$ gives $p^v equiv p^w q mod M$. Both sides are smaller than $M$, so they would be equal, contrary to unique factorization. Hence $M<=q^2$.

== 2.2. The two pure powers
Let $u$ be least with $p^u>=M$. Its remainder is supported on $k$, is coprime to $M$ and is indivisible by $p$. Thus it is a power of $q$ smaller than $M<=q^2$, leaving only 1 and $q$. Since $p^v<M$, we have $u>v$. If the remainder were 1, (2) would give $p^(u-v) equiv q mod M$. But $p^(u-v)<M$ since $p^u<p M$ and $v>=1$. Thus $p^(u-v)=q$, impossible. Consequently
$ p^u=q+a M, quad 1<=a<p. #h(14pt) "(3)" $

Finally let $d$ be least with $p^d>=q M$. Modulo $q M$, Lemma 2 leaves only 1 as the remainder, since $p$ is excluded by the first-crossing argument and every other prime divisor of $k$ divides $q M$. Write $p^d=1+h q M$ with $1<=h<p$. Since $p-1$ divides $p^d-1$ and is coprime to $q M$, it divides $h$. Hence
$ p^d =1+(p-1) q M. #h(14pt) "(4)" $

#pagebreak()
= 3. Eliminating the remaining factor
Equations (2) and (3) imply $p^(u+v) equiv 1 mod M$, as does (4) for $p^d$. Both powers belong to the half-open interval $[p M,p M^2)$. Indeed,
$ p M <= q M <= p^d < p q M < p M^2, $
and $M <= p^u < p M$ while $p <= p^v < M$. If the powers were different, the larger divided by the smaller would be an integer strictly between 1 and $M$ that is congruent to 1 modulo $M$. This is impossible. Therefore $d=u+v$. Multiplying (3) by $p^v$ and substituting (2) and (4) gives
$ a p^v + b = (p-1) q. #h(14pt) "(5)" $

== 3.1. The case $v=1$
By (5), $(p-1)q<= (p-1)(p+1)$. Hence $q=p+1$, forcing $p=2$ and $q=3$. Now $a=b=1$, and (2) gives $M=5$. Thus $k=2^A 3^B 5$. Apply Lemma 2 with $D=10$, $ell=5$, and $t=27$. Its remainder is 7, which is not supported on $k$. This contradicts the lemma.

== 3.2. The case $v>=2$
Eliminating $M$ from (2) and (3) gives
$ b p^u + a = (a p^v+b)q. $
Multiply by $p-1$ and apply (5) to find
$ b(p-1)p^u + a(p-1) = (a p^v + b)^2. #h(14pt) "(6)" $
Since $u>v$, reduction modulo $p^v$ yields $a(p-1) equiv b^2 mod p^v$. Both sides lie strictly between 0 and $p^2<=p^v$, so $a(p-1)=b^2$. Subtract these equal terms in (6) and divide by $p^v$ to obtain
$ b(p-1)p^(u-v) = a^2 p^v+2a b. $
It follows that $p divides 2a b$. As $1<=a,b<p$, this forces $p=2$ and $a=b=1$. The equation becomes $2^(u-v)=2^v+2$. For $v>=2$ the right side exceeds 2 and is congruent to 2 modulo 4, so it cannot be a power of 2. Both cases give contradictions, proving Theorem 1. $square$

= 4. Formalization
In #ref("https://github.com/qcheng-cbot/oeis-lean-proofs/blob/fb121058f33bd76b71b2147fe2bcd7345f31661c/A396967.lean")[#raw("A396967.lean")], the theorem #raw("A396967.at_most_two") establishes the bound using inclusion of prime supports. The theorem #raw("A396967.of_radicals") states the result for non-prime-powers directly in terms of radicals. Run #box(raw("lake build A396967")) to check both. The converse fails for $k=10$, since $16 mod 10=6$ introduces the prime 3.

= Reference
[1] M. De Vlieger. #ref(source)[Sequence A396967], _The On-Line Encyclopedia of Integer Sequences_, OEIS Foundation Inc. (2026). See the question in #ref(version)[revision 4].

#block(above:7pt)[#small[*Contributions.* OpenAI Codex developed the mathematical arguments, wrote the manuscript, and generated the Lean proofs and computational checks. Cheng Qian reviewed and verified the original results and takes responsibility for this submission. #ref("https://github.com/qcheng-cbot/oeis-lean-proofs")[Source code and verification instructions].]]
