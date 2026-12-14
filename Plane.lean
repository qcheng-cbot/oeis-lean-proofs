import Polar
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Tactic.FieldSimp

/-!
# Bounded connected components in the plane

For a finite family of unit circles through the origin, inversion sends
the interior of each disk to an open half-plane. Any strict sign class
meeting a disk is therefore connected. Exterior points can escape along
an entire ray. This identifies the bounded components of the complement
using ordinary planar coordinates.
-/
namespace A401663.Plane
open Set Real
noncomputable section

abbrev X := ℝ × ℝ
variable {n : ℕ}

def d (i : Fin n) (x : X) : ℝ := Polar.sqDist x (Polar.polar 1 i.val)

def complement (n : ℕ) : Set X := {x | ∀ i : Fin n, d i x ≠ 1}

def chamber (S : Set (Fin n)) : Set X :=
  {x | ∀ i, (i ∈ S → d i x < 1) ∧ (i ∉ S → 1 < d i x)}

def IsFace (n : ℕ) (F : Set X) : Prop :=
  Bornology.IsBounded F ∧ ∃ x ∈ complement n, connectedComponentIn (complement n) x = F

def invPt (x : X) : X := (x.1/(x.1^2+x.2^2), x.2/(x.1^2+x.2^2))

def L (i : Fin n) (x : X) : ℝ := 2 * (x.1 * cos i.val + x.2 * sin i.val)

theorem d_zero (i : Fin n) : d i 0 = 1 := by
  simp [d, Polar.sqDist, Polar.polar, Real.cos_sq_add_sin_sq]

theorem continuous_d (i : Fin n) : Continuous (d i) := by
  unfold d Polar.sqDist
  fun_prop

theorem L_zero (i : Fin n) : L i 0 = 0 := by simp [L]

theorem L_add (i : Fin n) (x y : X) (a b : ℝ) :
    L i (a • x + b • y) = a * L i x + b * L i y := by
  simp only [L, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem pos_sq {x : X} (h : x ≠ 0) : 0 < x.1^2 + x.2^2 := by
  by_cases ha : x.1 = 0
  · have hb : x.2 ≠ 0 := fun he => h (Prod.ext ha he)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hb)
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg _)

theorem inv_cont {x : X} (h : x ≠ 0) : ContinuousAt invPt x := by
  have h' := (pos_sq h).ne'
  unfold invPt
  fun_prop (disch := assumption)

theorem inv_inv (x : X) : invPt (invPt x) = x := by
  by_cases h : x = 0
  · simp [h,invPt]
  have hp := (pos_sq h).ne'
  have hs : (invPt x).1 ^ 2 + (invPt x).2 ^ 2 = 1 / (x.1^2 + x.2^2) := by
    simp only [invPt, div_pow, ← add_div]
    field_simp
  unfold invPt at hs ⊢
  rw [hs]
  ext <;> dsimp <;> field_simp

theorem inv_ne {x : X} (h : x ≠ 0) : invPt x ≠ 0 := by
  intro e
  apply h
  rw [← inv_inv x, e]
  simp [invPt]

theorem d_formula (i : Fin n) (x : X) :
    d i x - 1 = x.1^2 + x.2^2 - L i x := by
  simp only [d, L, Polar.sqDist, Polar.polar, one_mul]
  linear_combination Real.cos_sq_add_sin_sq (i.val : ℝ)

theorem d_inv_formula (i : Fin n) {x : X} (h : x ≠ 0) :
    d i (invPt x) - 1 = (1 - L i x) / (x.1^2 + x.2^2) := by
  rw [d_formula]
  have hp := (pos_sq h).ne'
  simp only [invPt,L]
  field_simp

theorem inv_in (i : Fin n) {x : X} (h : x ≠ 0) :
    d i (invPt x) < 1 ↔ 1 < L i x := by
  rw [← sub_neg, d_inv_formula i h, div_lt_iff₀ (pos_sq h), zero_mul, sub_neg]

theorem inv_out (i : Fin n) {x : X} (h : x ≠ 0) :
    1 < d i (invPt x) ↔ L i x < 1 := by
  rw [← sub_pos, d_inv_formula i h, div_pos_iff_of_pos_right (pos_sq h), sub_pos]

theorem inv_eq (i : Fin n) {x : X} (h : x ≠ 0) :
    d i (invPt x) = 1 ↔ L i x = 1 := by
  rw [← sub_eq_zero, d_inv_formula i h, div_eq_zero_iff, or_iff_left (pos_sq h).ne',
    sub_eq_zero, eq_comm]

/-- Inverted sign class. Each inequality cuts out a half-plane. -/
def halfChamber (S : Set (Fin n)) : Set X :=
  {x | ∀ i, (i ∈ S → 1 < L i x) ∧ (i ∉ S → L i x < 1)}

variable {S : Set (Fin n)} {x y : X}

theorem half_convex (S : Set (Fin n)) : Convex ℝ (halfChamber S) := by
  intro u hu v hv a b ha hb hab i
  rw [L_add]
  constructor
  · intro hi
    exact (convex_Ioi (𝕜 := ℝ) (1 : ℝ)) (x := L i u) ((hu i).1 hi)
      (y := L i v) ((hv i).1 hi) ha hb hab
  · intro hi
    exact (convex_Iio (𝕜 := ℝ) (1 : ℝ)) (x := L i u) ((hu i).2 hi)
      (y := L i v) ((hv i).2 hi) ha hb hab

theorem half_ne (hs : S.Nonempty) (hx : x ∈ halfChamber S) : x ≠ 0 := by
  obtain ⟨i,hi⟩ := hs
  rintro rfl
  have he := (hx i).1 hi
  rw [L_zero] at he
  exact not_lt_of_ge zero_le_one he

theorem chamber_ne (hs : S.Nonempty) (hx : x ∈ chamber S) : x ≠ 0 := by
  obtain ⟨i,hi⟩ := hs
  rintro rfl
  simpa [d_zero] using (hx i).1 hi

theorem inv_chamber (hx : x ≠ 0) : invPt x ∈ chamber S ↔ x ∈ halfChamber S := by
  simp only [chamber,halfChamber,mem_setOf_eq,inv_in _ hx,inv_out _ hx]

theorem chamber_image (hs : S.Nonempty) : chamber S = invPt '' halfChamber S := by
  ext u
  constructor
  · intro hu
    refine ⟨invPt u,(inv_chamber (inv_ne (chamber_ne hs hu))).mp ?_,inv_inv u⟩
    rwa [inv_inv]
  · rintro ⟨v,hv,rfl⟩
    exact (inv_chamber (half_ne hs hv)).mpr hv

theorem preconnected_chamber (hs : S.Nonempty) : IsPreconnected (chamber S) := by
  rw [chamber_image hs]
  exact (half_convex S).isPreconnected.image invPt
    fun _ hx => (inv_cont (half_ne hs hx)).continuousWithinAt

theorem chamber_subset (S : Set (Fin n)) : chamber S ⊆ complement n := by
  intro u hu i
  by_cases h : i ∈ S
  · exact ((hu i).1 h).ne
  · exact ((hu i).2 h).ne'

theorem chamber_mem {i : Fin n} (hx : x ∈ chamber S) : i ∈ S ↔ d i x < 1 := by
  refine ⟨(hx i).1,fun h => by_contra ?_⟩
  exact fun hn => (h.asymm ((hx i).2 hn))

theorem component_subset (hx : x ∈ chamber S) :
    connectedComponentIn (complement n) x ⊆ chamber S := by
  have hx' := mem_connectedComponentIn (chamber_subset _ hx)
  have hconn : IsPreconnected (connectedComponentIn (complement n) x) :=
    isPreconnected_connectedComponentIn
  intro u hu i
  constructor
  · intro hi
    by_contra! h
    obtain ⟨z,hz,e⟩ := hconn.intermediate_value hx' hu (continuous_d i).continuousOn
      (show (1 : ℝ) ∈ Icc (d i x) (d i u) from ⟨((hx i).1 hi).le,h⟩)
    exact connectedComponentIn_subset _ _ hz i e
  · intro hi
    by_contra! h
    obtain ⟨z,hz,e⟩ := hconn.intermediate_value hu hx' (continuous_d i).continuousOn
      (show (1 : ℝ) ∈ Icc (d i u) (d i x) from ⟨h,((hx i).2 hi).le⟩)
    exact connectedComponentIn_subset _ _ hz i e

theorem component_eq (hs : S.Nonempty) (hx : x ∈ chamber S) :
    connectedComponentIn (complement n) x = chamber S :=
  Subset.antisymm (component_subset hx)
    ((preconnected_chamber hs).subset_connectedComponentIn hx (chamber_subset S))

theorem chamber_bounded (hs : S.Nonempty) : Bornology.IsBounded (chamber S) := by
  obtain ⟨i,hi⟩ := hs
  refine isBounded_iff_forall_norm_le.mpr ⟨2,fun u hu => ?_⟩
  have hd := (hu i).1 hi
  simp only [d, Polar.sqDist, Polar.polar, one_mul] at hd
  have hx := abs_le.mp (abs_le_of_sq_le_sq (a := u.1 - cos i.val) (b := 1)
    (by linarith [sq_nonneg (u.2 - sin i.val)]) zero_le_one)
  have hy := abs_le.mp (abs_le_of_sq_le_sq (a := u.2 - sin i.val) (b := 1)
    (by linarith [sq_nonneg (u.1 - cos i.val)]) zero_le_one)
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le (abs_le.mpr ⟨by linarith [neg_one_le_cos i.val],by linarith [cos_le_one i.val]⟩)
    (abs_le.mpr ⟨by linarith [neg_one_le_sin i.val],by linarith [sin_le_one i.val]⟩)

/-- A point strictly beyond every disk stays outside along the full outward ray. -/
theorem outside_ray (h : ∀ i : Fin n, 1 < d i x) {t : ℝ} (ht : 1 ≤ t) :
    ∀ i : Fin n, 1 < d i (t • x) := by
  intro i
  have h0 : 0 < x.1^2+x.2^2-L i x := by rw [← d_formula]; exact sub_pos.mpr (h i)
  have h1 : 0 ≤ (t-1) * (x.1^2+x.2^2) :=
    mul_nonneg (sub_nonneg.mpr ht) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [← sub_pos, d_formula]
  convert mul_pos (show 0 < t by linarith) (add_pos_of_pos_of_nonneg h0 h1) using 1
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, L]
  ring

private theorem ray_unbounded (hx : x ≠ 0) :
    ¬ Bornology.IsBounded ((fun t : ℝ => t • x) '' Ici (1 : ℝ)) := by
  intro hb
  obtain ⟨C,hC⟩ := isBounded_iff_forall_norm_le.mp hb
  let t := max 1 (C / ‖x‖ + 1)
  have ht : 1 ≤ t := le_max_left _ _
  have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have ht' : C / ‖x‖ < t := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  have le : ‖t • x‖ ≤ C := hC _ ⟨t,ht,rfl⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < t)] at le
  exact ((div_lt_iff₀ hp).mp ht').not_ge le

theorem exterior_unbounded (h : ∀ i : Fin n, 1 < d i x) :
    ¬ Bornology.IsBounded (connectedComponentIn (complement n) x) := by
  intro hb
  by_cases hx : x = 0
  · subst x
    have hu : (univ : Set X) ⊆ complement n := by
      intro u _ i
      have hi := h i
      rw [d_zero] at hi
      exact (lt_irrefl _ hi).elim
    have hs := (isPreconnected_univ (α := X)).subset_connectedComponentIn (mem_univ 0) hu
    exact ray_unbounded (x := ((1 : ℝ), (0 : ℝ))) (by simp)
      (hb.subset ((subset_univ _).trans hs))
  · let f : ℝ → X := fun t => t • x
    have hc : Continuous f := by unfold f; fun_prop
    have hi : IsPreconnected (f '' Ici 1) := isPreconnected_Ici.image f hc.continuousOn
    have hm : x ∈ f '' Ici 1 := ⟨1, by simp, one_smul ℝ _⟩
    have hs : f '' Ici 1 ⊆ complement n := by
      rintro u ⟨t,ht,rfl⟩ i
      exact (outside_ray h ht i).ne'
    exact ray_unbounded hx (hb.subset (hi.subset_connectedComponentIn hm hs))

/-- Bounded components are exactly realized strict sign classes with an inside sign. -/
theorem face_iff {F : Set X} :
    IsFace n F ↔ F.Nonempty ∧ ∃ S : Set (Fin n), S.Nonempty ∧ chamber S = F := by
  constructor
  · rintro ⟨hb,x,hx,rfl⟩
    let S := {i : Fin n | d i x < 1}
    have hS : S.Nonempty := by
      by_contra h
      apply exterior_unbounded (x := x) (n := n) _ hb
      exact fun i => lt_of_le_of_ne (le_of_not_gt fun hl => h ⟨i,hl⟩) (hx i).symm
    have hm : x ∈ chamber S :=
      fun i => ⟨fun hi => hi, fun hi => lt_of_le_of_ne (le_of_not_gt hi) (hx i).symm⟩
    exact ⟨⟨x,mem_connectedComponentIn hx⟩,S,hS,(component_eq hS hm).symm⟩
  · rintro ⟨hF,S,hS,rfl⟩
    obtain ⟨x,hx⟩ := hF
    exact ⟨chamber_bounded hS,x,chamber_subset _ hx,component_eq hS hx⟩

theorem exterior_nonempty (n : ℕ) : (chamber (∅ : Set (Fin n))).Nonempty := by
  refine ⟨(3, 0),fun i => ⟨fun h => h.elim, fun _ => ?_⟩⟩
  rw [← sub_pos, d_formula]
  simp only [L]
  linarith [Real.cos_le_one i.val]

end
end A401663.Plane
