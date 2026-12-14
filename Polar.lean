import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The polar coordinates of the unit-circle arrangement in OEIS A401663

A nonzero point of polar radius below 2, with a chosen lift of its
argument, defines an open interval of width less than π. A unit circle
contains it strictly inside precisely when that interval contains a lift
of the direction of its center. Equality corresponds to an endpoint.
-/
namespace A401663.Polar
open Real
noncomputable section

def polar (r φ : ℝ) : ℝ × ℝ := (r*cos φ,r*sin φ)

def sqDist (x y : ℝ × ℝ) : ℝ := (x.1-y.1)^2 + (x.2-y.2)^2

theorem factor (r φ θ : ℝ) :
    sqDist (polar r φ) (polar 1 θ) - 1 = r * (r - 2*cos (φ-θ)) := by
  simp only [sqDist,polar,one_mul,Real.cos_sub]
  linear_combination r^2 * Real.cos_sq_add_sin_sq φ + Real.cos_sq_add_sin_sq θ

theorem inside_iff {r : ℝ} (hr : 0 < r) (φ θ : ℝ) :
    sqDist (polar r φ) (polar 1 θ) < 1 ↔ r < 2*cos (φ-θ) := by
  rw [← sub_neg, factor]
  simpa only [mul_zero,sub_neg] using
    (mul_lt_mul_iff_right₀ hr (b:=r-2*cos (φ-θ)) (c:=0))

theorem boundary_iff {r : ℝ} (hr : 0 < r) (φ θ : ℝ) :
    sqDist (polar r φ) (polar 1 θ) = 1 ↔ r = 2*cos (φ-θ) := by
  rw [← sub_eq_zero, factor, mul_eq_zero, or_iff_right hr.ne',sub_eq_zero]

/-- An interval chart on the universal cover of the punctured disk. -/
def st (r φ : ℝ) : ℝ × ℝ := (φ-arccos (r/2),φ+arccos (r/2))

def back (s t : ℝ) : ℝ × ℝ := (2*cos ((t-s)/2),(s+t)/2)

theorem width {r : ℝ} (hr : 0 < r) (ht : r < 2) (φ : ℝ) :
    (st r φ).1 < (st r φ).2 ∧ (st r φ).2 - (st r φ).1 < π := by
  have hb := Real.arccos_pos.mpr (show r/2 < 1 by linarith)
  have hp := Real.arccos_lt_pi_div_two.mpr (show 0 < r/2 by linarith)
  simp only [st]
  constructor <;> linarith

theorem radius {s t : ℝ} (hst : s < t) (h : t-s < π) :
    0 < (back s t).1 ∧ (back s t).1 < 2 := by
  have hp : 0 < cos ((t-s)/2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],by linarith⟩
  have lt := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) (show (t-s)/2 ≤ π by
    linarith [pi_pos]) (by linarith)
  rw [Real.cos_zero] at lt
  simp only [back]
  constructor <;> linarith

theorem back_st {r : ℝ} (hr : 0 < r) (ht : r < 2) (φ : ℝ) :
    back (st r φ).1 (st r φ).2 = (r,φ) := by
  simp only [back,st]
  rw [show (φ + arccos (r / 2) - (φ - arccos (r / 2))) / 2 = arccos (r / 2) by ring,
    Real.cos_arccos (by linarith) (by linarith)]
  congr 1 <;> ring

theorem st_back {s t : ℝ} (hst : s < t) (h : t-s < π) :
    st (back s t).1 (back s t).2 = (s,t) := by
  simp only [back,st]
  rw [show 2 * cos ((t - s) / 2) / 2 = cos ((t - s) / 2) by ring,
    Real.arccos_cos (by linarith) (by linarith [pi_pos])]
  congr 1 <;> ring

/-- Homeomorphism of the lifted polar and interval coordinate domains. -/
def chart : {x : ℝ × ℝ // 0 < x.1 ∧ x.1 < 2} ≃ₜ
    {u : ℝ × ℝ // u.1 < u.2 ∧ u.2 - u.1 < π} where
  toFun x := ⟨st x.val.1 x.val.2,width x.property.1 x.property.2 _⟩
  invFun u := ⟨back u.val.1 u.val.2,radius u.property.1 u.property.2⟩
  left_inv x := Subtype.ext (back_st x.property.1 x.property.2 _)
  right_inv u := Subtype.ext (st_back u.property.1 u.property.2)
  continuous_toFun := by unfold st; fun_prop
  continuous_invFun := by unfold back; fun_prop

private lemma lift (φ θ : ℝ) :
    ∃ k : ℤ, |φ-(θ+k*(2*π))| ≤ π := by
  have hp : 0 < 2*π := by linarith [pi_pos]
  refine ⟨⌊(φ-θ+π)/(2*π)⌋,abs_le.mpr ?_⟩
  constructor <;> linarith [Int.sub_floor_div_mul_nonneg (φ-θ+π) hp,
    Int.sub_floor_div_mul_lt (φ-θ+π) hp]

private lemma cosine (φ θ : ℝ) (k : ℤ) :
    cos |φ-(θ+k*(2*π))| = cos (φ-θ) := by
  rw [cos_abs,← sub_sub,Real.cos_sub_int_mul_two_pi]

theorem interval_iff {r : ℝ} (hr : 0 < r) (ht : r < 2) (φ θ : ℝ) :
    sqDist (polar r φ) (polar 1 θ) < 1 ↔
      ∃ k : ℤ, (st r φ).1 < θ+k*(2*π) ∧ θ+k*(2*π) < (st r φ).2 := by
  rw [inside_iff hr]
  simp only [st]
  have hb := Real.arccos_nonneg (r/2)
  have hu := Real.arccos_le_pi (r/2)
  have hc := Real.cos_arccos (show -1 ≤ r/2 by linarith) (by linarith)
  constructor
  · intro hin
    obtain ⟨k,hk⟩ := lift φ θ
    have lt : |φ-(θ+k*(2*π))| < Real.arccos (r/2) := by
      by_contra! h
      have le := Real.cos_le_cos_of_nonneg_of_le_pi hb hk h
      rw [cosine,hc] at le
      linarith
    exact ⟨k,by linarith [(abs_lt.mp lt).2],by linarith [(abs_lt.mp lt).1]⟩
  · rintro ⟨k,hl,hu'⟩
    have lt : |φ-(θ+k*(2*π))| < Real.arccos (r/2) := abs_lt.mpr ⟨by linarith,by linarith⟩
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) hu lt
    rw [cosine,hc] at h
    linarith

theorem endpoint_iff {r : ℝ} (hr : 0 < r) (ht : r < 2) (φ θ : ℝ) :
    sqDist (polar r φ) (polar 1 θ) = 1 ↔
      ∃ k : ℤ, θ+k*(2*π) = (st r φ).1 ∨ θ+k*(2*π) = (st r φ).2 := by
  rw [boundary_iff hr]
  simp only [st]
  have hb := Real.arccos_nonneg (r/2)
  have hu := Real.arccos_le_pi (r/2)
  have hc := Real.cos_arccos (show -1 ≤ r/2 by linarith) (by linarith)
  constructor
  · intro hin
    obtain ⟨k,hk⟩ := lift φ θ
    have eq : |φ-(θ+k*(2*π))| = Real.arccos (r/2) :=
      Real.strictAntiOn_cos.injOn ⟨abs_nonneg _,hk⟩ ⟨hb,hu⟩ (by rw [cosine,hc]; linarith)
    refine ⟨k,?_⟩
    rcases (abs_eq hb).mp eq with h | h
    · left; linarith
    · right; linarith
  · rintro ⟨k,hk⟩
    have eq : |φ-(θ+k*(2*π))| = Real.arccos (r/2) := by
      rw [abs_eq hb]
      rcases hk with h | h
      · left; linarith
      · right; linarith
    rw [← cosine φ θ k,eq,hc]
    linarith

theorem chart_inside {s t : ℝ} (hs : s<t) (h : t-s<π) (θ : ℝ) :
    sqDist (polar (back s t).1 (back s t).2) (polar 1 θ) < 1 ↔
      ∃ k : ℤ, s < θ+k*(2*π) ∧ θ+k*(2*π) < t := by
  rw [interval_iff (radius hs h).1 (radius hs h).2,st_back hs h]

theorem chart_boundary {s t : ℝ} (hs : s<t) (h : t-s<π) (θ : ℝ) :
    sqDist (polar (back s t).1 (back s t).2) (polar 1 θ) = 1 ↔
      ∃ k : ℤ, θ+k*(2*π) = s ∨ θ+k*(2*π) = t := by
  rw [endpoint_iff (radius hs h).1 (radius hs h).2,st_back hs h]

end
end A401663.Polar
