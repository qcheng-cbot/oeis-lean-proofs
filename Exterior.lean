import Plane
import Mathlib.Analysis.NormedSpace.Connected
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The unbounded face of the circle arrangement

The plane carries the product norm, so a norm sphere is a square frame.
Any two points outside all the closed disks can follow their outward
rays to a common frame of radius greater than two. The whole frame is
outside the disks and is connected.
-/

namespace A401663.Plane
open Set Real Metric

variable {n : ℕ} {x : X}

private theorem disk_norm_le_two {i : Fin n} (h : d i x ≤ 1) : ‖x‖ ≤ 2 := by
  simp only [d, Polar.sqDist, Polar.polar, one_mul] at h
  have hx := abs_le.mp (abs_le_of_sq_le_sq (a := x.1 - cos i.val) (b := 1)
    (by linarith [sq_nonneg (x.2 - sin i.val)]) zero_le_one)
  have hy := abs_le.mp (abs_le_of_sq_le_sq (a := x.2 - sin i.val) (b := 1)
    (by linarith [sq_nonneg (x.1 - cos i.val)]) zero_le_one)
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le (abs_le.mpr ⟨by linarith [neg_one_le_cos i.val], by linarith [cos_le_one i.val]⟩)
    (abs_le.mpr ⟨by linarith [neg_one_le_sin i.val], by linarith [sin_le_one i.val]⟩)

private theorem join_frame (hn : 0 < n) (hx : x ∈ chamber (∅ : Set (Fin n)))
    {R : ℝ} (hr : ‖x‖ ≤ R) :
    ∃ s ⊆ chamber (∅ : Set (Fin n)), x ∈ s ∧ IsPreconnected s ∧
      (s ∩ sphere (0 : X) R).Nonempty := by
  have ho : ∀ i : Fin n, 1 < d i x := fun i => (hx i).2 (notMem_empty _)
  have hp : 0 < ‖x‖ := by
    apply norm_pos_iff.mpr
    rintro rfl
    simpa [d_zero] using ho ⟨0, hn⟩
  let f : ℝ → X := fun t => t • x
  have hc : Continuous f := by unfold f; fun_prop
  refine ⟨f '' Ici 1, ?_, ⟨1, by simp, one_smul ℝ _⟩,
    isPreconnected_Ici.image f hc.continuousOn, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩ i
    exact ⟨fun h => h.elim, fun _ => outside_ray ho ht i⟩
  · have ht := (one_le_div hp).mpr hr
    refine ⟨f (R / ‖x‖), ⟨_, ht, rfl⟩, ?_⟩
    rw [mem_sphere_iff_norm, sub_zero]
    dsimp [f]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans ht),
      div_mul_cancel₀ _ hp.ne']

/-- The strict exterior of the disks is a single connected set. -/
theorem exterior_connected (n : ℕ) : IsConnected (chamber (∅ : Set (Fin n))) := by
  refine ⟨exterior_nonempty n, ?_⟩
  by_cases hn : 0 < n
  · apply isPreconnected_of_forall_pair
    intro x hx y hy
    let R := max 3 (max ‖x‖ ‖y‖)
    have hR : 2 < R := lt_of_lt_of_le (by norm_num : (2 : ℝ) < 3) (le_max_left _ _)
    obtain ⟨s, hs, xs, cs, meetS⟩ := join_frame hn hx
      (show ‖x‖ ≤ R from (le_max_left _ _).trans (le_max_right _ _))
    obtain ⟨t, ht, yt, ct, meetT⟩ := join_frame hn hy
      (show ‖y‖ ≤ R from (le_max_right _ _).trans (le_max_right _ _))
    have hrank : 1 < Module.rank ℝ X := by
      apply Module.one_lt_rank_of_one_lt_finrank
      norm_num [X, Module.finrank_prod]
    have sub : sphere (0 : X) R ⊆ chamber (∅ : Set (Fin n)) := by
      intro z hz i
      refine ⟨fun h => h.elim, fun _ => lt_of_not_ge ?_⟩
      rw [mem_sphere_iff_norm, sub_zero] at hz
      exact fun h => hR.not_ge (hz ▸ disk_norm_le_two h)
    refine ⟨t ∪ (s ∪ sphere 0 R), union_subset ht (union_subset hs sub),
      Or.inr (Or.inl xs), Or.inl yt, ?_⟩
    obtain ⟨z, zt, zr⟩ := meetT
    exact ct.union z zt (Or.inr zr) (cs.union' meetS (isPreconnected_sphere hrank 0 R))
  · have he : chamber (∅ : Set (Fin n)) = univ :=
      eq_univ_of_forall fun _ i => (hn (lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)).elim
    rw [he]
    exact isPreconnected_univ

/-- The component based at any exterior point is exactly the strict exterior. -/
theorem exterior_component_eq (hx : x ∈ chamber (∅ : Set (Fin n))) :
    connectedComponentIn (complement n) x = chamber (∅ : Set (Fin n)) :=
  Subset.antisymm (component_subset hx)
    ((exterior_connected n).isPreconnected.subset_connectedComponentIn hx (chamber_subset _))

/-- Among the complementary components, being unbounded characterizes the exterior. -/
theorem unbounded_component_iff {F : Set X} :
    (¬ Bornology.IsBounded F) ∧
      (∃ x ∈ complement n, connectedComponentIn (complement n) x = F) ↔
        F = chamber (∅ : Set (Fin n)) := by
  constructor
  · rintro ⟨hu, x, hx, rfl⟩
    apply exterior_component_eq
    intro i
    refine ⟨fun h => h.elim, fun _ => lt_of_le_of_ne (le_of_not_gt ?_) (hx i).symm⟩
    intro hi
    let S := {j : Fin n | d j x < 1}
    have hs : S.Nonempty := ⟨i, hi⟩
    have hm : x ∈ chamber S :=
      fun j => ⟨fun h => h, fun h => lt_of_le_of_ne (le_of_not_gt h) (hx j).symm⟩
    exact hu ((chamber_bounded hs).subset (component_subset hm))
  · rintro rfl
    obtain ⟨x, hx⟩ := exterior_nonempty n
    refine ⟨?_, x, chamber_subset _ hx, exterior_component_eq hx⟩
    rw [← exterior_component_eq hx]
    exact exterior_unbounded fun i => (hx i).2 (notMem_empty _)

/-- The complement of the circles has exactly one unbounded connected component. -/
theorem unique_unbounded_component (n : ℕ) :
    ∃! F : Set X, (¬ Bornology.IsBounded F) ∧
      ∃ x ∈ complement n, connectedComponentIn (complement n) x = F :=
  ⟨chamber ∅, unbounded_component_iff.mpr rfl, fun _ h => unbounded_component_iff.mp h⟩

end A401663.Plane
