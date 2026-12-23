#import "style.typ": *
#import "numbers.typ": *
#let title = "The sharp bound for digit-covering multipliers"
#let source = "https://github.com/qcheng-cbot/oeis-lean-proofs/tree/main/A381700-Sharp"
#show: body => sheet(title,body)
#headtitle(title)[Computer-assisted proof · AI-generated research note]

*Abstract.* For $n>=1$, let $b(n)$ be the least positive integer $k$ such that some digit of $k$ exceeds 1 and $k n$ contains every distinct digit of $n$. We prove that its maximum is 2332 and determine every maximizing input. A deletion argument reduces arbitrary input lengths to a finite computation verified in Lean.

= 1. The result

Write $D(x)$ for the set of decimal digits of a positive integer $x$, without leading zeros. Call a positive integer $k$ *allowed* if some digit of $k$ exceeds 1. It *works* for $n$ if it is allowed and $D(n) subset.eq D(k n)$. For example, $11 dot 16=176$ covers both digits, but 11 is forbidden. The least working multiplier for 16 is 26.

The OEIS sequences A381700 and A381946 #urlref("https://oeis.org/A381700")[[1]] #urlref("https://oeis.org/A381946")[[2]] give $n b(n)$ and $b(n)$, respectively. Greathouse asked whether $b(n)$ is bounded. An earlier note #urlref("https://www.alphaxiv.org/abs/2612.digit-covering-multipliers-uniform-bound")[[3]] proved $b(n) <= 10 thin 234 thin 567 thin 890$ by forcing all ten digits into the product. The exact bound below concerns coverage of the input digits alone.

#panel[
  *Theorem.* Put $M=41 thin 639 thin 587$, $P=10^11$ and $R_r=M sum_(i=0)^(r-1) P^i$ for $r>=1$. For every positive integer $n$ we have $b(n)<=2332$, with
  $ b(n)=2332 quad arrow.l.r.double quad n=R_r " for some integer " r>=2. $
  These inputs are obtained by writing #raw("00041639587") at least twice and removing the initial zeros of the entire string. The smallest is $R_2$.
]

= 2. Sharpness and the infinite family

Take $N=R_2$. Direct multiplication gives
$ N=4 thin 163 thin 958 thin 700 thin 041 thin 639 thin 587, quad
  2332 N=9 thin 710 thin 351 thin 688 thin 497 thin 103 thin 516 thin 884. $
Both digit sets are ${0,1,3,4,5,6,7,8,9}$. Of the 2331 smaller positive multipliers, 15 contain only zeros and ones. For each remaining $k$, the table counts the least digit missing from $k N$ among those in $N$. The counts sum to 2316, so every allowed $k<2332$ fails.
#align(center)[
  #table(columns:10,align:(left,)+9*(right,),inset:(x:6pt,y:4pt),
    table.hline(stroke:.7pt+deep),
    [Least missing digit],[0],[1],[3],[4],[5],[6],[7],[8],[9],
    table.hline(stroke:.4pt+rim),
    [Multipliers],[701],[547],[370],[242],[193],[110],[71],[50],[32],
    table.hline(stroke:.7pt+deep))
]
For every $1<=k<=2332$ we have $k M <= 2332 M=97 thin 103 thin 516 thin 884 < P$. Thus $k R_r$ consists of $r$ copies of $k M$, each padded on the left to eleven places except for the first copy. There is no carry between copies. For $r>=2$ this gives $D(k R_r)=D(k N)$, and taking $k=1$ gives $D(R_r)=D(N)$. Hence $b(R_r)=2332$ for every $r>=2$. Also $R_(r+1)=R_r+M P^r>R_r$, so these give infinitely many distinct examples.

#note[
  *The earlier numerical correction.* Section 3 of [3] proves $b(42 thin 941 thin 736 thin 805)=270$. The product $11 thin 594 thin 268 thin 937 thin 350$ contains all ten digits, including the final zero. The previously reported multiplier 5609 works but is larger than necessary.
]

#pagebreak()
= 3. Reducing arbitrary lengths to a finite check

Suppose there is a positive integer outside the family $cal(F)={R_r : r>=2}$ for which no allowed $k<=2331$ works. Choose the least such $n$. Its units digit is nonzero. Indeed, if $n=10m$ and $m in.not cal(F)$, minimality gives a multiplier for $m$ that also works for $n$, since a zero is appended to both $m$ and its product. If $m in cal(F)$, then $333 M=13 thin 865 thin 982 thin 471$ contains all nine nonzero digits, so 333 works for $10m$ by the block calculation.

== Column multiplication

Read the digits $d_0,d_1,d_2,dots$ from right to left. After $j$ digits write $s_j=sum_(i=0)^(j-1) d_i 10^i$ and put $S_j={d_i : 0<=i<j}$. For each allowed $k<=2331$, let $q_j(k)$ be the carry and $T_j(k)$ the set of product digits already written. Starting with zero carries and empty sets, use
$ t=k d_j+q_j(k), quad q_(j+1)(k)=floor(t/10), quad T_(j+1)(k)=T_j(k) union {t mod 10}. $
At each cut, $q_j(k)=floor(k s_j/10^j)<k$ and the emitted digits are the low $j$ places of $k s_j$, including zeros. This holds initially, and adding $k d_j 10^j$ gives the displayed update. For any unread part $v>=0$ we therefore have
$ k(s_j+10^j v) = (k s_j mod 10^j) + 10^j (k v + q_j(k)). $

*Stopping at this digit.* If $d_(j-1)!=0$, test the input ending here. Its product has at least $j$ digits because $k>=1$. The exact test is $S_j subset.eq T_j(k) union D(q_j(k))$, with $D(0)=nothing$ for a zero carry. For example, $6 dot 102=612$ lacks 0. Counting a zero carry would falsely accept 6. If the new input digit is zero, only longer inputs are possible.

== Recognizing the family

Compare the arriving digits to #raw("78593614000") repeated indefinitely. Start at state 0. A mismatch sends the state permanently to 20. In a state $0<=p<=19$, compare with digit $p mod 11$ of this block, indexed from zero. A match advances to $p+1$, except that 19 advances to 9. Thus state 19 occurs exactly after $19+11t$ matching digits, $t>=0$. The first such length is $2 dot 11-3$, since we omit three initial zeros of $R_2$. Each additional copy adds eleven digits. A valid input ends in state 19 exactly when it belongs to $cal(F)$.

== Two rules for discarding extensions

*All digits.* If any $T_j(k)$ contains all ten digits, every extension works with that $k$, as does the current end whenever valid. No later column can change an emitted digit.

*Repeated carries.* After testing the current end, suppose that two cuts $1<=i<j$ have the same family state, $S_i=S_j$ and $q_i(k)=q_j(k)$ for every allowed $k<=2331$. For a strict extension write $n=s_j+10^j v$ with $v>0$. Delete the intervening digits to obtain $m=s_i+10^i v<n$.

Since $S_i=S_j$, we have $D(m)=D(n)$. Processing $v$ from equal states gives identical family membership, so $m in.not cal(F)$. For every candidate $k$, the higher digits agree since
$ k v+q_i(k)=k v+q_j(k). $
The lower digit sets satisfy $T_i(k) subset.eq T_j(k)$ because the algorithm only adds digits to the sets. Hence $D(k m) subset.eq D(k n)$. By minimality some allowed $k<=2331$ works for $m$, hence for $n$, a contradiction.

#note[*Order of the tests.* The deletion argument uses $v>0$. Before applying it, we must check the number that ends at the current digit whenever that end is valid.]

#pagebreak()
= 4. Exhaustion and verification

Start at each units digit 1 through 9. The following procedure must succeed on every branch. Each recursive call retains its own suffix history. Only the current branch is used for comparisons.

#panel[
  #set text(size:11.2pt)
  #set par(leading:.58em,spacing:.61em)
  + Read one digit. Update the digit sets, carries and family state.
  + If a product suffix already contains all ten digits, succeed.
  + If the new digit is nonzero and the state is not 19, require a working multiplier for the current end. Fail if there is none.
  + If the repeated-carry rule applies, succeed.
  + Fail if 64 digits have been read. Otherwise require success for every next digit from 0 through 9.
]

The classification run below passed every end test and left no unresolved branches. In fact every branch ended by column #deepest. This excludes the least counterexample of Section 3 for inputs of *any* length. Together with Section 2 it proves the theorem. $square$

== Reproduction

The C++17 classification run tests 2316 allowed multipliers through 2331. A second, direct check uses 2317 through 2332, omits the family state and tests every valid end. Both start looking for repeated carries at column 10. Delaying this test only adds work.

#align(center)[
 #set text(size:10.2pt)
 #table(columns:(1.1fr,1fr,1fr,1fr,1fr),align:(left,right,right,right,right),
   table.hline(stroke:.7pt+deep),
   table.header([Run],[Visited],[All digits],[Repeats],[Expanded]),
   ..countrow,
   [Direct],[65,675,318,759],[59,087,384,343],[20,402,541],[6,567,531,875],
   table.hline(stroke:.7pt+deep))
]

The last three columns partition the visited nodes. Each expansion produces ten children. Since $t<=10 k-1<=23 thin 319$, the column calculation fits in 16 bits. Neither run stores the whole input as a machine integer. A separate review program compared the literal block pattern and sums of carries. It also closed all branches by column 44.

== Formal verification
The Lean 4.24.0 kernel checks the witness $N$, the infinite family and the reduction to a finite statement. A separate Lean program splits the calculation into $9 dot 10 dot 10 = 900$ groups by the final three digits, testing shorter inputs en route. It compares carries for all $1<=k<=2331$, testing eligibility before accepting a witness. It checks for repetitions at every level.

All 900 groups passed using #raw("native_decide"), which additionally trusts the Lean compiler and native execution. The theorems #raw("maximum"), #raw("equality_cases") and #raw("first_equality") give the maximum, all maximizers and the smallest one, respectively. No C++ results are supplied to Lean.

== References and data
#block[
 #set text(size:10.2pt)
 #set par(leading:.38em,spacing:.52em)
 [1] A. Sada and M. F. Hasler. #urlref("https://oeis.org/A381700")[OEIS A381700]. C. R. Greathouse IV posed the #urlref("https://github.com/oeis/oeisdata/blob/64fd192bbacf0f8c4954e4003c76943fe7f412c3/seq/A381/A381700.seq#L8")[question] in April 2025 and recorded $b(1749023865)=1454$ in #urlref("https://oeis.org/history?seq=A381700")[revision 44].

 [2] M. F. Hasler and A. Sada. #urlref("https://oeis.org/A381946")[OEIS A381946]. Least allowed multiplier covering the input digits, 2025.

 [3] C. Qian. #urlref("https://www.alphaxiv.org/abs/2612.digit-covering-multipliers-uniform-bound")[A uniform bound for digit-covering multipliers], 14 December 2026, §3. See also #urlref("https://github.com/oeis/oeisdata/blob/87449b184980b1d97b3afe6b232e8181181097a3/seq/A381/A381700.seq#L8")[A381700, revision 47].

 #urlref(source)[*Proof files, source and logs*] · SHA-256 of #raw("PROOF.sha256") \
 #text(font:"DejaVu Sans Mono",size:8.6pt,fill:deep,read("proof-id.txt").trim())
]

#small[*Disclosure.* OpenAI Codex developed the mathematics, wrote the manuscript and code, and ran the checks. This research note has not been externally peer reviewed.]
