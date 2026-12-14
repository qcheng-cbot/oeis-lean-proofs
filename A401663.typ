#import "style14.typ": *
#show: body => paper("The region counts in OEIS A401663",body,full-title:"Counting the regions of unit circles at integer angles")
#show: body => {set par(leading:.58em,spacing:.84em); body}
#let source="https://oeis.org/A401663"
#let history="https://oeis.org/history?seq=A401663"
#let tab="https://oeis.org/A401663/b401663.txt"
#let warm=rgb("#a8431f")
#let count-table(..rows)=table(columns:(1.1fr,1fr,1fr,1fr),align:center,inset:(x:3pt,y:3pt),stroke:none,
  fill:(x,y)=>if y==0 {rgb("#e7f4ef")} else if calc.even(y){rgb("#f1f5f8")},..rows.pos())
#title[Counting the regions of unit circles \ at integer angles]
#abstract[We determine every row of Scott R. Shannon’s table A401663. A region is specified by a consecutive block of center directions in an open semicircle. The number of digons can then be computed from a pair of fractions bracketing $1/pi$. This gives arbitrarily long runs of increases by two and arbitrarily long plateaus. The prediction based on steps of 44 breaks down when a constant run ends at row 688. Lean 4 checks the angular cells, the counting identities and the arithmetic of the rotation.]
#small[*Keywords*   Circle arrangements, semicircles, irrational rotations, Farey fractions.]

= 1. Main results

Draw $n>=2$ circles of radius one, with centers $(cos i,sin i)$ for $i=0,...,n-1$. Let $T(n,k)$ count the bounded faces with $k$ sides, each side being an arc between consecutive vertices. Every circle passes through the origin. In #ref(source)[OEIS A401663], Shannon describes patterns in these counts and asks whether they persist. Write $D_n=T(n,2)$.

#result[*Theorem 1.* Every bounded face has two, three or four sides. The counts satisfy
$ T(n,3)=3n-2 D_n, quad T(n,4)=n(n-5)/2 + D_n. $
We have $D_2=D_3=D_4=3$. For $n>=5$, choose nonnegative integers $h,l,p,q$ with
$ 1<=h,l<=n<=h+l, quad p pi<h, quad l<q pi, quad h q-l p=1. #h(10pt) "(1)" $
Such choices always exist. For any of them,
$ D_n=cases(h & "if " p " is even",l & "if " q " is even",2 n-h-l & "if both are odd".) #h(15pt) "(2)" $]

#grid(columns:(128pt,114pt,1fr),gutter:9pt,
align(center+horizon,image("six.svg",width:128pt)),
align(center+horizon,image("zoom.svg",width:108pt)),
block[#set text(size:10.4pt)
#count-table([$n$],[$D_n$],[$T(n,3)$],[$T(n,4)$],
  [3],[3],[3],[0],[4],[3],[6],[1],[5],[3],[9],[3],[6],[5],[8],[8],
  [7],[7],[7],[14],[8],[7],[10],[19])])

#small[*Figure 1.* Six circles give five digons (orange), eight triangles (green) and eight quadrilaterals (blue). The middle image enlarges the origin to reveal the three narrowest digons.]

*Corollary 2.* $D_n$ is odd and $D_(n+1)-D_n$ is either 0 or 2. Consequently the changes in the triangle count are respectively $+3$ and $-1$, and the changes in the quadrilateral count are $n-2$ and $n$. Both types of run have unbounded length.

#pagebreak()
#show: body => {set par(leading:.49em,spacing:.68em); body}
= 2. The geometry of a face
Sort the center angles cyclically, lifting them to an increasing sequence $(theta_i)_(i in ZZ)$ with $theta_(i+n)=theta_i+2pi$. Irrationality of $pi$ rules out coincident or antipodal directions. The origin belongs to all circles. Every other vertex lies on just two, since a point other than the origin lies at distance one from at most two points of the unit circle.

A point strictly outside every closed disk can escape to infinity along its radial ray. Indeed, membership in the disk of direction $theta$ along the ray of angle $phi$ requires $0<r<=2cos(phi-theta)$ for positive radius $r$. These rays connect outside the circle of radius 2, giving a single exterior face. All remaining faces lie inside a disk and have $0<r<2$.

== 2.1. Describing a bounded face
Put $beta=arccos(r/2)$ and $(s,t)=(phi-beta,phi+beta)$. These coordinates satisfy $0<t-s<pi$ and determine the point by $phi=(s+t)/2$ and $r=2cos((t-s)/2)$, up to simultaneously adding $2pi$ to both endpoints. The point is inside a disk precisely when a lift of its center direction lies in $(s,t)$.

The directions in this interval form a nonempty consecutive block $theta_i,...,theta_j$ with $theta_j-theta_i<pi$. Each such block, taken up to simultaneous shift of the indices by $n$, gives one face. Indeed the coordinate domain
$ theta_(i-1)<s<theta_i, quad theta_j<t<theta_(j+1), quad t-s<pi #h(12pt) "(3)" $
is convex and nonempty by choosing $s,t$ close to the inner endpoints. Different blocks cannot be joined in the complement of the circles, since membership in a disk would change. For a fixed block the angle chart is continuous in both directions. Fix a lift of one included direction. Every other included direction must lie within $pi$ of it, which fixes its lift uniquely. Thus the set of included centers determines the block, even if it contains all the centers.

There are $n$ singleton blocks. Each unordered pair of distinct directions determines exactly one other block by including all directions along its shorter arc. The number of bounded faces is therefore $R=n(n+1)/2$.

== 2.2. Counting sides
Replace the inequalities in (3) by weak ones. The resulting compact polygon is the closure of (3) by convexity. Its continuous image under the inverse chart is the closed face, by compactness and density. Away from the origin the map is injective. Indeed $r$ fixes $beta$, and distinct lifts of the same point differ by a full turn in $s$, more than its available range. Every corner with $0<t-s<pi$ lies on two distinct circles and is a vertex.

The sides $s=theta_i$ and $t=theta_j$ always occur in (3). Only for $i=j$ do they join at $t=s$. This point at $r=2$ lies on just one circle, so the two pieces form one arc. The two outer sides, on $s=theta_(i-1)$ and $t=theta_(j+1)$, occur precisely when respectively adjoining the preceding or the following center keeps the span below $pi$. Each straight side of (3) gives a single arc with no interior vertex, since the opposite endpoint ranges between consecutive directions. The edge $t-s=pi$, if present, collapses to the single vertex at the origin.

A singleton has at least one outer side, as at most one angular gap exceeds $pi$. Thus every bounded face has two to four sides. Crossing into the exterior removes the only included center, so exactly the singletons border it. The inner sides total $2 R-n$. The outer sides total $2(R-n)$, since each nonsingleton block has exactly two ways to delete an end. Hence the bounded faces have $4R-3n$ sides counted with multiplicity. Comparing this with $2 D_n+3 T(n,3)+4 T(n,4)$ gives the two identities of Theorem 1.

#pagebreak()
#show: body => {set par(leading:.55em,spacing:.78em); body}
= 3. From digons to successive angles
For $2<=n<=4$ all directions lie in $[0,n-1]$ of length less than $pi$. The full block and the two end singletons give the three digons, each incident with the origin by (3). For $n>=5$ every gap is less than $pi$ already for the first five directions. Every singleton then has three sides and a digon corresponds exactly to a block maximal under extension at either end.

Slide an open semicircle $(s,s+pi)$ forward. Its content changes at events $s=i+k pi$ for $0<=i<n$, $k in ZZ$. At even $k$ a center leaves, and at odd $k$ one enters. Events never coincide. The maximal blocks are precisely the contents between an entry and an immediately following exit. Indeed the block from $theta_i$ to $theta_j$ is maximal precisely when $theta_(i-1)<theta_j-pi$ and $theta_i<theta_(j+1)-pi$. Then the events at $theta_j-pi$ and $theta_i$ are consecutive, in the indicated order, and conversely. Thus the edge $t-s=pi$ meets the closed rectangle in a segment, so every digon touches the origin. Each maximal block is counted once per full turn.

Over a full turn there are as many entry-to-exit as exit-to-entry changes. Translation by $pi$ interchanges the event types. Thus $D_n$ counts all changes of type over one half-turn, with each gap charged to its initial event. Take $i=0,...,n-1$ as representatives. Each labels a different orbit under this translation, and shifting both events preserves whether they differ in type.

== 3.1. The next event
A pair satisfying (1) exists at $n=1$ with $(h,l,p,q)=(1,1,0,1)$. Keep a pair as $n$ increases until $n=h+l$. For the next step replace the lower fraction $p/h$ by $(p+q)/(h+l)$ if the mediant is below $1/pi$, and replace the upper fraction $q/l$ otherwise. Irrationality precludes equality. The determinant remains one and (1) holds at $n+1$.

Let $a=h-p pi>0$ and $b=q pi-l>0$. From event $i$, every positive displacement is of the form $d+k pi$ with $0<=i+d<n$, $d,k in ZZ$. Set $A=q d+l k$ and $B=p d+h k$. The determinant identity yields
$ d=h A-l B, quad k=q B-p A, quad d+k pi=a A+b B. $
Both $A,B$ must be nonnegative. A negative coefficient forces the other to be positive and then $abs(d)>=h+l>=n$. Also $i<l$ forces $A>=1$, while $i+h>=n$ forces $B>=1$. Taking the smallest allowed values gives the following feasible displacements, hence the nearest events.
#align(center,table(columns:(1.5fr,1fr,1fr,1fr,1fr),align:center,inset:(x:8pt,y:3pt),stroke:none,
  fill:(x,y)=>if y==0 {rgb("#e7f4ef")} else if calc.even(y){rgb("#f1f5f8")},
[Initial index],[$(A,B)$],[$d$],[$k$],[Count],
[$i<n-h$],[$(1,0)$],[$h$],[$-p$],[$n-h$],
[$n-h<=i<l$],[$(1,1)$],[$h-l$],[$q-p$],[$h+l-n$],
[$l<=i<n$],[$(0,1)$],[$-l$],[$q$],[$n-l$]))
Sum the last column where $k$ is odd. The determinant excludes two even numerators. The three remaining cases give (2), completing the proof. $square$

== 3.2. Six circles
For $n=6$ use $h=4$, $l=3$, $p=q=1$. From $i=0,1$ the next event has displacement $4-pi$ and the type changes. From $i=2$ the displacement is 1 and the type stays the same. From $i=3,4,5$ it is $pi-3$ and the type changes. This gives the five digons in Figure 1.

#pagebreak()
= 4. Changes of the counts and long runs
At $n=h+l$ we may already use the updated fractions, so (1) can always be chosen with $n<h+l$. The same pair works for both $n$ and $n+1$. Formula (2) gives an increase of two if $p,q$ are both odd, and zero otherwise. This proves the parity and step claims of Corollary 2, using $D_5=3$ and the initial counts.

#result[*Theorem 3.* For any positive integer $L$ there is a $t>=5+L$ such that, for all $0<=j<=L$,
$ D_(t-j)=t-2j, quad D_(t+j)=t. $]

*Proof.* Both $h$ and $l$ in (1) tend to infinity uniformly with $n$. Indeed $p<h$ and $q<=l$ by (1), the latter since $l p+1<=l h$. If $h$ stays bounded along a subsequence, the positive number $a$ of Section 3.1 is bounded below by a positive constant, since there are only finitely many possible pairs $(h,p)$. The identity $l a+h b=pi$ would bound $l$ too, contradicting $n<=h+l$. The argument for bounded $l$ is symmetric.

If both numerators are odd, the same pair works at $t=h+l$, where (2) gives $D_t=t$. Otherwise $D_n$ equals one of $h,l$. The preceding paragraph therefore implies that the counts are unbounded. Choose a sufficiently late increase of two and use a pair with $n<h+l$ at that step. Now both numerators are odd, and we may assume $h,l>L+5$. The pair works at every $t-j$ with $0<=j<=L$, so (2) gives $D_(t-j)=t-2j$. The updated pair at $t$ has a fraction with even numerator $p+q$ and denominator $t$, and remains valid through $t+L$. This gives $D_(t+j)=t$ and proves both Theorem 3 and the last claim of Corollary 2. $square$

== 4.1. A constant run that ends beyond the published table
The entry reports a pattern of the form $44k+4$ near the ends of constant runs. Formula (2) gives the following exact values, using $3.14159265<pi<3.14159266$ to check (1).
#align(center,table(columns:(1.2fr,1fr,1fr,1fr),align:center,inset:(x:8pt,y:3pt),stroke:none,
 fill:(x,y)=>if y==0 {rgb("#e7f4ef")} else if calc.even(y){rgb("#f1f5f8")},
[$n$],[$p slash h$],[$q slash l$],[$D_n$],
[332],[7/22],[99/311],[331],
[333–354],[7/22],[106/333],[333],
[355–688],[113/355],[106/333],[333],
[689],[113/355],[219/688],[335]))
The last row of this plateau is 688, and the next increase occurs at 689. Neither index is 4 modulo 44. Thus the pattern cannot be universal under either indexing convention.

#align(center,image("runs.svg",width:83%))
#small[*Figure 2.* Digons for $2<=n<=720$. The highlighted run has 356 rows.]

#pagebreak()
= 5. Verification and scope
== 5.1. The formal statements
In the Lean files a direction is indexed by the integer angle in radians. The directed distance $w(i,j)$ is the representative of $j-i$ in $[0,2pi)$. A block runs from $i$ to $j$ precisely when $w(i,j)<pi$, with every intervening direction included. With $i$ rotated to 0, (3) uses the four endpoints
$ a=-g_i^-, quad b=0, quad c=w(i,j), quad d=c+g_j^+, $
where $g_i^-$ and $g_j^+$ are the nearest positive gaps before $i$ and after $j$. An extension on the left exists exactly when $c-a<pi$. The analogous test on the right is $d-b<pi$.

#result[*Formal computation.* #raw("Faces.lean") identifies the count of nonempty angular cells by their incident sides, with the singleton convention, with #raw("A401663.T"). The theorems #raw("regions"), #raw("digon_formula"), #raw("digon_step"), #raw("digon_odd"), #raw("digon_plateau") and #raw("digon_runs") establish the stated formulas and run results for that count.]

The proof is divided across six modules. #raw("Polar") treats disk membership and the change of variables in lifted angles. #raw("Cells") checks convexity, connectedness and the boundary intervals below $t-s=pi$. #raw("Faces") proves the connectedness of the corresponding planar images and the side tests above. #raw("SideCount") supplies the finite counting identities, including $n=2,3,4$. #raw("Angles") connects the maximal blocks to the next angular event. #raw("A401663") proves the arithmetic claims in Sections 3 and 4.

The original development used the written proof in Section 2 to identify the cells with the planar regions. Section 2 proves that the projected cells exhaust the bounded complementary components without duplication, that sides give graph edges, and that the singleton tip joins two pieces while the diagonal collapses to the origin. The six modules above do not formalize these geometric identifications.

*Supplement, 14 December 2026.* An independent #ref("https://github.com/qcheng-cbot/oeis-lean-proofs/blob/fb121058f33bd76b71b2147fe2bcd7345f31661c/PlanarProof.md")[Lean proof by inversion] identifies the bounded planar components and their sides. The theorem #raw("Plane.count_eq_T") in #raw("PlanarCounts.lean") equates the resulting counts with the table. #raw("Borders.lean") proves the claim about faces sharing an edge with the exterior.

== 5.2. An independent check
The other intersection of circles with centers $u,v$ is $u+v$. We ordered the incident arcs at every vertex by tangent direction and followed the face on the left of each oriented arc, removing the one unbounded face. The program #raw("check_A401663.py") certifies the angle comparisons using rational bounds for $pi$. It reproduced all 594 published entries and independently confirmed the rows at 332, 333, 688 and 689.

= References
#small[S. R. Shannon, #ref(source)[OEIS A401663], _The On-Line Encyclopedia of Integer Sequences_, OEIS Foundation Inc., 2026. See #ref(history)[revision 24, 11 November 2026] and the #ref(tab)[table of 594 terms].]

#small[For the classical three-gap calculation behind Section 3.1 see T. van Ravenstein, #ref("https://doi.org/10.1017/S1446788700031062")[_The Three Gap Theorem (Steinhaus Conjecture)_], J. Austral. Math. Soc. Ser. A 45 (1988), 360–370, Theorem 2.2. Here we give the calculation directly to track event parity.]

#block(above:7pt)[#small[*Contributions.* OpenAI Codex developed the mathematical arguments, wrote the manuscript, and generated the Lean proofs and computational checks. Cheng Qian reviewed and verified the original results and takes responsibility for this submission. #ref("https://github.com/qcheng-cbot/oeis-lean-proofs")[Source code and verification instructions].]]
