# From bounded faces to the entries of A401663

*Formal supplement to [Counting the regions of unit circles at integer angles](A401663.pdf), 14 December 2026.*

The original GitHub PDF describes the scope of its original Lean development. This supplement supplies an independent proof of the geometric reduction by inversion. Its endpoint is [`Plane.count_eq_T`](PlanarCounts.lean), an equality between a count defined using the topology of the plane and the finite table used in the arithmetic argument. The archived PDF and the previously checked results are unchanged.

## What Lean counts

For $0\le i<n$ put $u_i=(\cos i,\sin i)$ and let $d_i(x)$ denote the **squared** Euclidean distance from $x$ to $u_i$. All angles are in radians. A face is a bounded connected component of

$$
U=\{x\in\mathbb R^2 : d_i(x)\ne1\text{ for all }i\}.
$$

Delete every point on two or more circles from the topological frontier of a face. Each remaining connected component counts as one side. The theorem [`piece_iff_edge`](Edge.lean) proves that these components are exactly the full edges lying on the frontier. Here an edge is an entire connected component of one circle after all its intersections with other circles are removed. Thus a shared vertex contributes no side, and a smooth arc counts once even when two angular coordinates describe different parts of it. The definitions are in [Plane](Plane.lean) and [ArcDef](ArcDef.lean), with vertex deletion proved in [Pieces](Pieces.lean).

## 1. Identifying bounded faces

Let $S$ record which disks contain a point strictly. On $U$, the sign of every $d_i(x)-1$ stays constant on each connected component by the intermediate value theorem. Every point of the all-outside class lies on a ray to infinity in that class. Such a component is unbounded. To connect any two exterior points, choose a square centered at the origin with half-width at least three and large enough to contain them. Its boundary is a sphere for the maximum norm on the coordinate plane. It is connected, and lies strictly outside all the disks. Joining the rays to this boundary proves [uniqueness of the unbounded component](Exterior.lean).

Fix a nonempty set $S$ of inside signs. Its strict sign class is bounded, since it lies in a unit disk. To prove connectedness, apply inversion $I(x)=x/\lVert x\rVert_2^2$ away from zero. All circles pass through zero. The identity

$$
d_i(I(x))-1=\frac{1-2u_i\cdot x}{\lVert x\rVert_2^2}
$$

turns every strict disk test into a strict linear inequality. Their intersection is convex and excludes zero because $S$ is nonempty. Inversion is continuous there and is its own inverse. Consequently each realized nonempty pattern gives one bounded face. This is [`face_iff`](Plane.lean).

For a point inside some disk, write its polar coordinates as $(r,\phi)$ with $0<r<2$. The included directions are those in the open interval with endpoints $\phi\pm\arccos(r/2)$, taken modulo $2\pi$. Its length is less than $\pi$. Thus every nonempty pattern is a consecutive block with first direction $i$ and last direction $j$, of directed width $w(i,j)<\pi$. Conversely, widening a short block slightly at each end realizes it with both endpoints of the interval in gaps. The first and last directions are unique. [Blocks](Blocks.lean) proves realization and uniqueness, and [Census](Census.lean) proves the bijection with bounded faces. Singletons and the shorter arcs for unordered pairs give $n(n+1)/2$ bounded faces.

## 2. Counting actual sides

Fix a face and an index $k$. At a point on circle $k$ alone, every other sign persists in a neighborhood. For such a point $x$, the identity

$$
d_k(tx)-1=t(t-1)\lVert x\rVert_2^2
$$

shows that moving radially across $t=1$ switches exactly sign $k$. Conversely, if both strict patterns occur, their inverted points satisfy all the same strict inequalities except the one for $k$. The segment joining these points crosses the line $2u_k\cdot x=1$ while all other inequalities stay strict. This crossing is nonzero. The intersection of that line with the remaining open half-planes is convex. Its image under inversion is connected.

It follows that each feasible one-sign change contributes exactly one full side. The proof uses [Crossing](Crossing.lean), [CutGeometry](CutGeometry.lean), [Pieces](Pieces.lean), and [Edge](Edge.lean). In [Neighbors](Neighbors.lean), the feasible changes are precisely deletion of a distinct endpoint or addition of an adjacent direction that keeps the width below $\pi$. For a singleton, deletion produces the empty pattern and is counted only once. This recovers the side formula in [SideCount](SideCount.lean) without any assumption about how chart boundaries project.

## 3. Conclusions and scope

The table below uses the namespace `A401663.Plane`. Each result applies to the actual planar arrangement.

| Claim | Lean theorem |
| --- | --- |
| Unique unbounded component | [`Plane.unique_unbounded_component`](Exterior.lean) |
| Two intersection points and no nonzero triple intersection | [`Plane.intersection_iff`](Intersections.lean), `Plane.triple_intersection` |
| Figure 1 table and the six-circle sweep | [`Plane.figure_one`](SmallRows.lean), `Plane.six_events`, `Plane.six_digons` |
| Total number of bounded faces | [`total_faces`](Census.lean) |
| Count by side number equals the angular table | [`count_eq_T`](PlanarCounts.lean) |
| Every bounded face has two, three or four sides | [`classification`](PlanarCounts.lean) |
| Every digon touches the origin | [`touches_origin`](PlanarCounts.lean), using [inverted rays](Origin.lean) |
| Exactly the singleton blocks share an edge with the exterior. These are triangles for $n\ge5$. | [`borders_iff`, `border_triangle`](Borders.lean) |
| The count identities, small cases, and formula for $n\ge5$ | [`equations`, `formula`](PlanarCounts.lean), using [`Frame.exists_frame`](A401663.lean) |
| Odd digon count and both types of change in all three columns | [`odd`, `increments`](PlanarCounts.lean) |
| Constant run from 333 through 688 and failure of the proposed congruence | [`plateau_counterexample`](PlanarCounts.lean) |
| Arbitrarily long runs of each type | [`runs`](PlanarCounts.lean) |

The identities use natural-number equalities with the negative terms moved to the other side. The formalization proves the results by inversion. The original chart-based exposition remains an alternative written argument. The definitions start at $n=2$, as in [OEIS A401663](https://oeis.org/A401663). These proofs do not address priority or publication status.

## Reproduction and disclosure

Use Lean 4.24.0 and the pinned Mathlib version. From the repository root run `lake exe cache get`, `lake build`, then `lake env lean Audit.lean`. The last command displays the principal statements and their axiom dependencies. The separate script `check_A401663.py` walks directed circular arcs to test finite examples. It is not a premise of any theorem.

OpenAI Codex developed the supplemental mathematical arguments, implemented the Lean proofs, and wrote this note. The supplement makes no claim of independent human verification of the new code.
