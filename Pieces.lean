import ArcDef

/-!
# Components of the regular boundary

A connected subset of the frontier avoiding intersection vertices
cannot switch from one circle to another. Consequently, if the regular
portion of each circle is preconnected, every nonempty portion is
exactly one side of the face.
-/
namespace A401663.Plane
open Set
open scoped Classical
variable {n : ℕ} {F : Set X} {i : Fin n} {x : X}

theorem chamber_open (S : Set (Fin n)) : IsOpen (chamber S) := by
  simp only [chamber,setOf_forall]
  refine isOpen_iInter_of_finite (fun j => ?_)
  by_cases hj : j ∈ S
  · simpa [hj] using isOpen_lt (continuous_d j) (continuous_const (y := (1 : ℝ)))
  · simpa [hj] using isOpen_lt (continuous_const (y := (1 : ℝ))) (continuous_d j)

/-- A boundary point of any bounded face lies on at least one circle. -/
theorem frontier_circle (hf : IsFace n F) (hx : x ∈ frontier F) :
    ∃ i : Fin n, d i x = 1 := by
  obtain ⟨_,S,_,rfl⟩ := face_iff.mp hf
  by_contra! h
  apply hx.2
  rw [(chamber_open S).interior_eq]
  intro j
  constructor
  · intro hj
    have sub : chamber S ⊆ {y | d j y ≤ 1} := fun _ hy => ((hy j).1 hj).le
    exact lt_of_le_of_ne (closure_minimal sub
      (isClosed_le (continuous_d j) continuous_const) hx.1) (h j)
  · intro hj
    have sub : chamber S ⊆ {y | 1 ≤ d j y} := fun _ hy => ((hy j).2 hj).le
    exact lt_of_le_of_ne (closure_minimal sub
      (isClosed_le continuous_const (continuous_d j)) hx.1) (h j).symm

/-- Taking the regular boundary deletes exactly the intersection vertices. -/
theorem regular_eq (hf : IsFace n F) :
    regular n F = frontier F \ {y | ∃ i j : Fin n, i ≠ j ∧ d i y = 1 ∧ d j y = 1} := by
  ext y
  constructor
  · rintro ⟨k,hk⟩
    refine ⟨hk.1,?_⟩
    rintro ⟨i,j,hij,hi,hj⟩
    by_cases e : i = k
    · subst i
      exact hk.2.2 j (Ne.symm hij) hj
    · exact hk.2.2 i e hi
  · rintro ⟨hy,hn⟩
    obtain ⟨i,hi⟩ := frontier_circle hf hy
    exact ⟨i,hy,hi,fun j hji hj => hn ⟨j,i,hji,hj,hi⟩⟩

private theorem arc_sub : arc F i ⊆ regular n F := fun _ h => ⟨i,h⟩

theorem regular_component_subset (hx : x ∈ arc F i) :
    connectedComponentIn (regular n F) x ⊆ arc F i := by
  let U := ⋂ j : {j : Fin n // j ≠ i}, {y : X | d j.val y ≠ 1}
  let V := {y : X | d i y ≠ 1}
  have hU : IsOpen U := isOpen_iInter_of_finite fun j =>
    isOpen_ne_fun (continuous_d j.val) continuous_const
  have hV : IsOpen V := isOpen_ne_fun (continuous_d i) continuous_const
  have cover : regular n F ⊆ U ∪ V := by
    rintro y ⟨j,hj⟩
    by_cases e : j = i
    · subst j
      exact .inl (mem_iInter.mpr fun k => hj.2.2 k.val k.property)
    · exact .inr (hj.2.2 i (Ne.symm e))
  have only (y : X) (hy : y ∈ regular n F) (hu : y ∈ U) : y ∈ arc F i := by
    obtain ⟨j,hj⟩ := hy
    by_cases e : j = i
    · rwa [← e]
    · exact (mem_iInter.mp hu ⟨j,e⟩ hj.2.1).elim
  have sub := connectedComponentIn_subset (regular n F) x
  intro y hy
  have ry := sub hy
  apply only y ry
  by_contra hu
  have hv := (cover ry).resolve_left hu
  have cx : x ∈ connectedComponentIn (regular n F) x :=
    mem_connectedComponentIn (arc_sub hx)
  have ux : x ∈ U := mem_iInter.mpr fun k => hx.2.2 k.val k.property
  obtain ⟨z,hz,uz,vz⟩ := isPreconnected_connectedComponentIn U V hU hV
    (sub.trans cover) ⟨x,cx,ux⟩ ⟨y,hy,hv⟩
  exact vz (only z (sub hz) uz).2.1

theorem regular_component_eq (hx : x ∈ arc F i) (h : IsPreconnected (arc F i)) :
    connectedComponentIn (regular n F) x = arc F i :=
  Subset.antisymm (regular_component_subset hx) (h.subset_connectedComponentIn hx arc_sub)

/-- The number of connected components after deleting the vertices is
the number of circles with nonempty regular portions. -/
theorem piece_count (F : Set X) (h : ∀ i : Fin n, IsPreconnected (arc F i)) :
    sideNumber n F = (Finset.univ.filter (fun i : Fin n => (arc F i).Nonempty)).card := by
  let I := Finset.univ.filter (fun i : Fin n => (arc F i).Nonempty)
  have hi (i : Fin n) : i ∈ (I : Set (Fin n)) ↔ (arc F i).Nonempty := by simp [I]
  have eq : pieces n F = arc F '' (I : Set (Fin n)) := by
    ext A
    constructor
    · rintro ⟨y,⟨j,hj⟩,rfl⟩
      exact ⟨j,(hi j).mpr ⟨y,hj⟩,(regular_component_eq hj (h j)).symm⟩
    · rintro ⟨j,hj,rfl⟩
      obtain ⟨y,hy⟩ := (hi j).mp hj
      exact ⟨y,arc_sub hy,regular_component_eq hy (h j)⟩
  have inj : InjOn (arc F) (I : Set (Fin n)) := by
    intro j hj k _ he
    obtain ⟨y,hy⟩ := (hi j).mp hj
    have hk : y ∈ arc F k := he ▸ hy
    exact by_contra fun hne => hk.2.2 j hne hy.2.1
  rw [sideNumber,eq,ncard_image_of_injOn inj,ncard_coe_finset]

end A401663.Plane
