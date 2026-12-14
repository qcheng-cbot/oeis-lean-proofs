import Plane
import Mathlib.Analysis.Real.Pi.Irrational

/-!
# Intersections of the circles in A401663

All circles pass through the origin. The other common point of two distinct
circles is the sum of their centers. Inversion turns uniqueness into a pair
of linear equations. No third circle can contain that second point.
-/

namespace A401663.Plane
open Real
noncomputable section

variable {n : ℕ} {i j k : Fin n} {x : X}

/-- The center at the integer angle i, measured in radians. -/
def center (i : Fin n) : X := Polar.polar 1 i.val

/-- Distinct integer angles cannot differ by an integer multiple of π. -/
theorem center_det_ne (hij : i ≠ j) :
    cos (i.val : ℝ) * sin j.val - sin i.val * cos j.val ≠ 0 := by
  rw [mul_comm (cos _), mul_comm (sin (i.val : ℝ)), ← sin_sub]
  intro h
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp h
  by_cases e : m = 0
  · rw [e, Int.cast_zero, zero_mul] at hm
    have he := sub_eq_zero.mp hm.symm
    exact hij (Fin.ext (by exact_mod_cast he.symm))
  · apply (irrational_pi.intCast_mul e).ne_int ((j.val : ℤ) - i.val)
    push_cast
    exact hm

theorem center_injective (n : ℕ) : Function.Injective (@center n) := by
  intro i j e
  by_contra h
  apply center_det_ne h
  have h₁ := congrArg Prod.fst e
  have h₂ := congrArg Prod.snd e
  simp only [center, Polar.polar, one_mul] at h₁ h₂
  rw [h₁, h₂]
  ring

theorem center_sum_ne (hij : i ≠ j) : center i + center j ≠ 0 := by
  intro e
  apply center_det_ne hij
  have h₁ := congrArg Prod.fst e
  have h₂ := congrArg Prod.snd e
  simp only [center, Polar.polar, one_mul, Prod.fst_add, Prod.snd_add,
    Prod.fst_zero, Prod.snd_zero] at h₁ h₂
  linear_combination sin (j.val : ℝ) * h₁ - cos (j.val : ℝ) * h₂

theorem center_sum_on (i j : Fin n) : d i (center i + center j) = 1 := by
  simp [d, center, Polar.sqDist, Polar.polar, Real.cos_sq_add_sin_sq]

private theorem lines_unique (hij : i ≠ j) {u v : X}
    (hi : L i u = L i v) (hj : L j u = L j v) : u = v := by
  unfold L at hi hj
  apply Prod.ext
  · apply mul_left_cancel₀ (center_det_ne hij)
    linear_combination sin (j.val : ℝ) / 2 * hi - sin (i.val : ℝ) / 2 * hj
  · apply mul_left_cancel₀ (center_det_ne hij)
    linear_combination cos (i.val : ℝ) / 2 * hj - cos (j.val : ℝ) / 2 * hi

private theorem invert_circle (hx : x ≠ 0) (hi : d i x = 1) : L i (invPt x) = 1 := by
  apply (inv_eq i (inv_ne hx)).mp
  rwa [inv_inv]

/-- A nonzero common point is the sum of the two centers. -/
theorem intersection_eq_sum (hij : i ≠ j) (hx : x ≠ 0)
    (hi : d i x = 1) (hj : d j x = 1) : x = center i + center j := by
  have hs := center_sum_ne hij
  have hsj : d j (center i + center j) = 1 := by rw [add_comm, center_sum_on]
  have e := lines_unique hij
    ((invert_circle hx hi).trans (invert_circle hs (center_sum_on i j)).symm)
    ((invert_circle hx hj).trans (invert_circle hs hsj).symm)
  simpa only [inv_inv] using congrArg invPt e

/-- The circles have precisely the two stated intersection points. -/
theorem intersection_iff (hij : i ≠ j) :
    d i x = 1 ∧ d j x = 1 ↔ x = 0 ∨ x = center i + center j := by
  constructor
  · rintro ⟨hi,hj⟩
    exact or_iff_not_imp_left.mpr (fun hx => intersection_eq_sum hij hx hi hj)
  · rintro (rfl|rfl)
    · exact ⟨d_zero i,d_zero j⟩
    · exact ⟨center_sum_on i j, by rw [add_comm,center_sum_on]⟩

theorem unique_nonzero_intersection (hij : i ≠ j) :
    ∃! y : X, y ≠ 0 ∧ d i y = 1 ∧ d j y = 1 := by
  refine ⟨center i + center j, ⟨center_sum_ne hij, (intersection_iff hij).mpr (.inr rfl)⟩, ?_⟩
  exact fun y hy => intersection_eq_sum hij hy.1 hy.2.1 hy.2.2

/-- Three distinct circles can meet only at the origin. -/
theorem triple_intersection (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : d i x = 1) (hj : d j x = 1) (hk : d k x = 1) : x = 0 := by
  by_contra hx
  have e := (intersection_eq_sum hij hx hi hj).symm.trans (intersection_eq_sum hik hx hi hk)
  exact hjk (center_injective n (add_left_cancel e))

end
end A401663.Plane
