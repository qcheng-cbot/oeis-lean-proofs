import CutGeometry
import Crossing
import Pieces

/-!
# Face sides are entire edges of the arrangement

An edge of a circle is a connected component of that circle after deleting
every intersection with another circle. The sign of any other circle is
constant along an edge by the intermediate value theorem. Each nonempty
regular portion of a face on one circle is exactly one such edge.
-/
namespace A401663.Plane
open Set
variable {n : ℕ} {S : Set (Fin n)} {i : Fin n} {x : X} {F : Set X}

def punctured (i : Fin n) : Set X :=
  {x | d i x = 1 ∧ ∀ j : Fin n, j ≠ i → d j x ≠ 1}

theorem arc_eq_edge (hn : 2 ≤ n) (hx : x ∈ arc (chamber S) i) :
    arc (chamber S) i = connectedComponentIn (punctured i) x := by
  have hxu : x ∈ punctured i := hx.2
  have sub : arc (chamber S) i ⊆ punctured i := fun _ h => h.2
  rw [arc_eq_cut hn] at hx sub ⊢
  refine Subset.antisymm ((cut_connected hn S i).subset_connectedComponentIn hx sub) ?_
  have hxc := mem_connectedComponentIn hxu
  have hconn : IsPreconnected (connectedComponentIn (punctured i) x) :=
    isPreconnected_connectedComponentIn
  have hsub := connectedComponentIn_subset (punctured i) x
  intro y hy
  refine ⟨(hsub hy).1,fun j hj => ⟨fun h => ?_,fun h => ?_⟩⟩
  · by_contra! he
    obtain ⟨z,hz,hz'⟩ := hconn.intermediate_value hxc hy (continuous_d j).continuousOn
      (show (1 : ℝ) ∈ Icc (d j x) (d j y) from ⟨((hx.2 j hj).1 h).le,he⟩)
    exact (hsub hz).2 j hj hz'
  · by_contra! he
    obtain ⟨z,hz,hz'⟩ := hconn.intermediate_value hy hxc (continuous_d j).continuousOn
      (show (1 : ℝ) ∈ Icc (d j y) (d j x) from ⟨he,((hx.2 j hj).2 h).le⟩)
    exact (hsub hz).2 j hj hz'

theorem face_arc_eq_edge (hn : 2 ≤ n) (hf : IsFace n F) (hx : x ∈ arc F i) :
    arc F i = connectedComponentIn (punctured i) x := by
  obtain ⟨_,S,_,rfl⟩ := face_iff.mp hf
  exact arc_eq_edge hn hx

/-- A geometric edge is a whole component between intersection vertices. -/
def IsEdge (n : ℕ) (E : Set X) : Prop :=
  ∃ i : Fin n, ∃ y ∈ punctured i, connectedComponentIn (punctured i) y = E

/-- The two definitions of a side coincide, point-set component by
point-set component, before taking cardinalities. -/
theorem piece_iff_edge (hn : 2 ≤ n) (hf : IsFace n F) {E : Set X} :
    E ∈ pieces n F ↔ IsEdge n E ∧ E ⊆ frontier F := by
  obtain ⟨_,S,_,rfl⟩ := face_iff.mp hf
  have hp (i : Fin n) : IsPreconnected (arc (chamber S) i) := by
    rw [arc_eq_cut hn]
    exact cut_connected hn _ _
  constructor
  · rintro ⟨y,⟨i,hy⟩,rfl⟩
    rw [regular_component_eq hy (hp i)]
    exact ⟨⟨i,y,hy.2,(arc_eq_edge hn hy).symm⟩, fun _ h => h.1⟩
  · rintro ⟨⟨i,y,hy,rfl⟩,sub⟩
    have h : y ∈ arc (chamber S) i := ⟨sub (mem_connectedComponentIn hy),hy⟩
    exact ⟨y,⟨i,h⟩,(regular_component_eq h (hp i)).trans (arc_eq_edge hn h)⟩

end A401663.Plane
