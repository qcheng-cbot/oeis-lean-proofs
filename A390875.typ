#import "style.typ": *
#show: body => paper("Termination of triangle parity routing for even moduli",body)
#let source = "https://oeis.org/A390875"
#let revision = "https://github.com/oeis/oeisdata/blob/1b18b5f06cfffbf385b0256daadbd6b6e455673e/seq/A390/A390875.seq#L1-L5"

#title[Termination of triangle parity routing \ for even moduli]

#abstract[We prove the exclusion of even moduli recorded as an empirical observation in OEIS A390875. For every positive even modulus $k$, every rule and every initially active vertex, the process starting at $(1,1,1)$ halts in fewer than $9(k/2)^3$ transfers. If we continue the process past a zero, the sequence of active vertices repeats every nine steps after the first transfer. The corresponding invertible additions force a return to the all-ones vector, which can occur only after a zero. We formalize the result in Lean 4.]

#small[*Keywords*   Finite dynamics, modular arithmetic, parity, stopping time, formal verification.]

= 1. The process and the question

Number the vertices of a triangle cyclically by $0,1,2$. At time $t$ let $a_t$ be the active vertex and $x_t$ the vector of values in $(ZZ slash k ZZ)^3$. Initially $x_0=(1,1,1)$. Fix a bit $r_i$ at each vertex $i$. When $i=a_t$ and $r_i=1$, send to $i+1$ for an even value and $i-1$ for an odd value, using indices modulo three. When $r_i=0$, exchange the two directions. Parity refers to the representative in $0,...,k-1$.

If $j$ receives the transfer, set $a_(t+1)=j$ and replace $x_t(j)$ by $x_t(j)+x_t(i)$ modulo $k$. All other entries retain their values. Stop if the new value at $j$ is zero. Silverstein’s sequence #ref(source)[A390875] lists moduli admitting a rule that never stops. Its entry #ref(revision)[[1]] reports a search through $600 thin 000 thin 000$ and identifies the exclusion of even moduli as unproved.

#result[*Theorem 1.* Let $k$ be positive and even. For each of the eight rules and every choice of $a_0$, the first stopping time $T$ exists and satisfies $1 <= T < 9(k/2)^3$. Consequently every term of A390875 is odd.]

= 2. The active vertices repeat

Continue the updates indefinitely, even after a zero. The original stopping time is the first $t>=1$ with $x_t(a_t)=0$. As $2 divides k$, reduction modulo two commutes with every addition and preserves every routing decision. Thus $P_t=(a_t, x_t mod 2)$ follows precisely the unrestricted dynamics modulo two.

*Lemma 2.* For every $t>=1$, we have $P_(t+9)=P_t$.

*Proof.* Rotation permits $a_0=0$ while permuting the rule bits. Starting with $P_0=(0,111)$, add the sender’s parity to the receiver’s parity modulo two at each step. The table records the first nine receivers and the identical states at times one and ten. Triples are in vertex order $0,1,2$.

#let row(a,b,c,d,e,f) = (raw(a),raw(b),raw(c),raw(d),raw(e),raw(f))
#align(center,table(
  columns:(1fr,1.45fr,1.6fr,1fr,1.45fr,1.6fr),
  align:center, inset:(x:3pt,y:4pt),stroke:none,
  fill:(x,y)=> if y==0 { rgb("#eaf5f1") } else if calc.even(y) { rgb("#f0f5f8") },
  [$r$],[$a_1 dots a_9$],[$P_1=P_(10)$],[$r$],[$a_1 dots a_9$],[$P_1=P_(10)$],
  ..row("000","101212020","(1,101)","100","212012120","(2,110)"),
  ..row("001","101201012","(1,101)","101","202102021","(2,110)"),
  ..row("010","120201020","(1,101)","110","210102010","(2,110)"),
  ..row("011","121021210","(1,101)","111","202121010","(2,110)")))
Since the update of $P_t$ is deterministic, $P_1=P_(10)$ proves the lemma by induction. $square$

== Example with modulus four

Take $a_0=0$ and $r=001$. Vertex $0$ sends $1$ to vertex $1$. The new value $2$ is even, so vertex $1$ sends it back. The table shows the run through the first zero, at time $10$.

#align(center,table(
  columns:(1.6fr,)+(1fr,)*11,
  align:center, inset:(x:2pt,y:4pt),stroke:none,
  fill:(x,y)=> if y==0 { rgb("#eaf5f1") } else if x==11 { rgb("#fcefe9") },
  [$t$], ..range(11).map(t => raw(str(t))),
  [$a_t$], .."01012010121".clusters().map(t => raw(t)),
  [$x_t$], ..("111","121","321","311","312","112","122","322","312","313","303").map(t => raw(t))))


#pagebreak()
= 3. A return in the full residue space

In the example on page 1, times $1$ and $10$ have the same active vertex and parity vector but different residues. To force a return modulo $k$, we exploit the repeating sequence of transfers.

For distinct vertices $i,j$, let $S_(i j)$ denote the transfer from $i$ to $j$ on value vectors. This map is invertible over $ZZ slash k ZZ$ because subtracting the unchanged value at $i$ from the new value at $j$ recovers the old one. We will use this inverse only when both vertices are known.

*Lemma 3.* Write $M=(k/2)^3$. There is an integer $d$ with $1<=d<=M$ such that
$ x_(1+9d) = x_1 quad "and" quad x_(9d)=(1,1,1). $

*Proof.* Consider the $M+1$ times $1+9u$ for $0<=u<=M$. By Lemma 2 all their parity vectors coincide. A prescribed parity leaves exactly $k/2$ choices for each coordinate. Hence the $M+1$ vectors have at most $M$ possible values. Choose $0<=u<v<=M$ with
$ x_(1+9v)=x_(1+9u), quad "and put" quad d=v-u. $

For any $s>=1$, the transfers from times $s$ and $s+9d$ use the same sender and receiver by Lemma 2. Applying the inverse of this common transfer yields
$ x_(s+1+9d)=x_(s+1) quad ==> quad x_(s+9d)=x_s. $
Starting at the repeated vectors and undoing $9u$ transfers gives $x_(1+9d)=x_1$.

The step back to time $9d$ requires separate care. Lemma 2 gives $a_(1+9d)=a_1=j$, say, but the sender $a_(9d)$ may differ from $a_0$. The vector $x_1$ has value $2$ modulo $k$ at $j$ and value $1$ at both other vertices. Whichever vertex sent to $j$ had value $1$. Undoing the transfer therefore recovers $2-1=1$ modulo $k$ at $j$, proving $x_(9d)=(1,1,1)$. $square$

*Example continued.* With $k=4$ and $r=001$, continuing after time $10$ gives
$ (a_(35), x_(35))=(1,110), quad (a_(36), x_(36))=(2,111), quad (a_(37), x_(37))=(1,121). $
Thus $d=4$ works. At time $36$ the values are back to their initial ones, even though the active vertex has changed from $0$ to $2$. The entire state at time $37$ agrees with that at time $1$.

= 4. The first zero

*Proof of Theorem 1.* Apply Lemma 3 and examine the transfer that produced $x_(9d)$. The sender retained its value, so it sent $1$. The receiver ended with $1$, hence its previous value at time $9d-1$ was $1-1=0$ modulo $k$. Since $k>=2$, no initial entry was zero. Only the receiver changes value, so this zero must have arisen at some receiving step $t$ with $1<=t<=9d-1$. Taking the earliest such step among all vertices gives
$ 1 <= T <= 9d-1 < 9M. $
Up to this first zero the unrestricted process agrees with the original process. This proves the claim, including $k=2$, when the first transfer already produces zero. $square$

= 5. Formal verification

The file #ref("https://github.com/qcheng-cbot/oeis-lean-proofs/blob/fb121058f33bd76b71b2147fe2bcd7345f31661c/A390875.lean")[#raw("A390875.lean")] uses the namespace #raw("OpenMath.Triangle"). The function #raw("run") gives the unrestricted dynamics and #raw("hit") tests whether the newly active entry is zero. The proof of #raw("parity_table") checks all eight rules and all three starting vertices by reduction in Lean. The theorem #raw("halts_even") proves existence, minimality and the bound on $T$. Its corollary #raw("no_even_member") excludes every even modulus. To verify the proof, run #box(raw("lake build A390875")) in the project root.

= Reference
#block[#set par(hanging-indent:16pt,justify:false)
[1] R. Silverstein. #ref(source)[Sequence A390875]. _The On-Line Encyclopedia of Integer Sequences_, OEIS Foundation Inc., 2026. See the comments in #ref(revision)[revision 52, July 14, 2026].]

#block(above:7pt)[#small[*Contributions.* OpenAI Codex developed the mathematical arguments, wrote the manuscript, and generated the Lean proofs and computational checks. Cheng Qian reviewed and verified the original results and takes responsibility for this submission. #ref("https://github.com/qcheng-cbot/oeis-lean-proofs")[Source code and verification instructions].]]
