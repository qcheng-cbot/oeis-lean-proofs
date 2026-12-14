import Census

/-!
# Digons touch the common point

If the block cannot be extended to the right, a direction normal to its
first radius points weakly into all the required half-planes of its inverted
chamber. The analogous direction for the left end is normal to the last
radius. A ray to infinity in the inverted chamber gives a sequence of
face points arbitrarily close to the origin.
-/
namespace A401663.Plane
open Set Real
open scoped Classical
noncomputable section
variable {n : ℕ} {i j : Fin n}

private theorem inv_bound {x : X} (h : x ≠ 0) : ‖invPt x‖ ≤ 1 / ‖x‖ := by
  have hq : ‖x‖^2 ≤ x.1^2 + x.2^2 := by
    rw [Prod.norm_def, norm_eq_abs, norm_eq_abs]
    rcases max_choice |x.1| |x.2| with e | e <;> rw [e, sq_abs]
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · exact le_add_of_nonneg_left (sq_nonneg _)
  have he : invPt x = (1 / (x.1^2 + x.2^2)) • x := by
    ext <;> simp [invPt,div_eq_mul_inv,mul_comm]
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr (pos_sq h)),
    div_mul_eq_mul_div,one_mul]
  exact (div_le_div_iff₀ (pos_sq h) (norm_pos_iff.mpr h)).mpr (by simpa [sq] using hq)

private theorem origin_of_ray {S : Set (Fin n)} (hS : S.Nonempty)
    (he : (chamber S).Nonempty) {v : X} (hv : v ≠ 0)
    (hdir : ∀ k, (k ∈ S → 0 ≤ L k v) ∧ (k ∉ S → L k v ≤ 0)) :
    (0 : X) ∈ frontier (chamber S) := by
  refine ⟨Metric.mem_closure_iff.mpr ?_, fun hi => chamber_ne hS (interior_subset hi) rfl⟩
  rw [chamber_image hS, image_nonempty] at he
  obtain ⟨x,hx⟩ := he
  intro ε hε
  let t := (1/ε + ‖x‖ + 1) / ‖v‖
  have nv : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have ht : 0 < t := div_pos (by positivity) nv
  have hlarge : 1/ε < ‖x + t • v‖ := by
    have heq : ‖t • v‖ = 1/ε + ‖x‖ + 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      exact div_mul_cancel₀ _ nv.ne'
    have hle := norm_sub_le (x + t • v) x
    rw [add_sub_cancel_left, heq] at hle
    linarith
  have hy : x + t • v ∈ halfChamber S := by
    intro k
    have e := L_add k x v 1 t
    rw [one_smul,one_mul] at e
    rw [e]
    exact ⟨fun hk => lt_add_of_lt_of_nonneg ((hx k).1 hk)
        (mul_nonneg ht.le ((hdir k).1 hk)),
      fun hk => add_lt_of_lt_of_nonpos ((hx k).2 hk)
        (mul_nonpos_of_nonneg_of_nonpos ht.le ((hdir k).2 hk))⟩
  have h0 := half_ne hS hy
  refine ⟨invPt _,(inv_chamber h0).mpr hy,?_⟩
  rw [dist_zero_left]
  exact (inv_bound h0).trans_lt ((one_div_lt (norm_pos_iff.mpr h0) hε).mpr hlarge)

private theorem sine_diff (i k : Fin n) :
    sin (w i k) = sin ((k.val : ℝ) - i.val) := by
  obtain ⟨z,hz⟩ := (spec i k).1
  rw [hz, show 2*(z : ℝ)*π = z*(2*π) by ring, sin_add_int_mul_two_pi]

private theorem sine_nonneg (h : w i j < π) : 0 ≤ sin (w i j) :=
  sin_nonneg_of_nonneg_of_le_pi (spec _ _).2.1 h.le

private theorem sine_nonpos (h : ¬ w i j < π) : sin (w i j) ≤ 0 := by
  have ne : i ≠ j := fun e => h (by rw [e,diag]; exact pi_pos)
  have hs : w j i < π := (opp i j ne).resolve_left (fun l => h l.2.1) |>.2.1
  have hg := sine_nonneg hs
  rw [sine_diff, ← neg_sub, sin_neg] at hg
  rwa [sine_diff, ← neg_nonneg]

private theorem orth_ne (i : Fin n) :
    (-sin (i.val : ℝ), cos i.val) ≠ (0 : X) := by
  intro e
  have h := Real.sin_sq_add_cos_sq (i.val : ℝ)
  have h1 : -sin (i.val : ℝ) = 0 := congrArg Prod.fst e
  have h2 : cos (i.val : ℝ) = 0 := congrArg Prod.snd e
  rw [neg_eq_zero.mp h1,h2] at h
  norm_num at h

private theorem left_block (i j k : Fin n) :
    k ∈ block i j ↔ w k j ≤ w i j := by
  obtain ⟨⟨p,hp⟩,h0,h1⟩ := spec i j
  obtain ⟨⟨q,hq⟩,hq0,_⟩ := spec i k
  obtain ⟨⟨r,hr⟩,hr0,_⟩ := spec k j
  change w i k ≤ w i j ↔ _
  constructor
  · intro hk
    rw [eq_of_lift (a := k) (b := j) (x := w i j - w i k)
      ⟨p-q, by push_cast; linarith⟩ (by linarith) (by linarith)]
    linarith
  · intro hk
    rw [eq_of_lift (a := i) (b := k) (x := w i j - w k j)
      ⟨p-r, by push_cast; linarith⟩ (by linarith) (by linarith)]
    linarith

/-- With one unavailable extension, the block chamber reaches the origin. -/
theorem origin_of_missing (hn : 2 ≤ n) (h : w i j < π)
    (hm : ¬ SideCount.leftExt w i j ∨ ¬ SideCount.rightExt w i j) :
    (0 : X) ∈ frontier (chamber (block i j)) := by
  have he := chamber_block_nonempty hn h
  rcases hm with hl | hr
  · apply origin_of_ray (block_nonempty i j) he (neg_ne_zero.mpr (orth_ne j))
    intro k
    have e : L k (-(-sin (j.val : ℝ),cos j.val)) = 2 * sin (w k j) := by
      rw [sine_diff,sin_sub]
      simp only [L, Prod.fst_neg, Prod.snd_neg]
      ring
    rw [e,left_block]
    exact ⟨fun hk => mul_nonneg (by norm_num) (sine_nonneg (hk.trans_lt h)),
      fun hk => mul_nonpos_of_nonneg_of_nonpos (by norm_num)
        (sine_nonpos fun lt => hl ⟨k,lt_of_not_ge hk,lt⟩)⟩
  · apply origin_of_ray (block_nonempty i j) he (orth_ne i)
    intro k
    have e : L k (-sin (i.val : ℝ),cos i.val) = 2 * sin (w i k) := by
      rw [sine_diff,sin_sub]
      simp only [L]
      ring
    rw [e]
    change (w i k ≤ w i j → _) ∧ (¬ w i k ≤ w i j → _)
    exact ⟨fun hk => mul_nonneg (by norm_num) (sine_nonneg (hk.trans_lt h)),
      fun hk => mul_nonpos_of_nonneg_of_nonpos (by norm_num)
        (sine_nonpos fun lt => hr ⟨k,lt_of_not_ge hk,lt⟩)⟩

theorem digon_origin (hn : 2 ≤ n) (h : w i j < π) (hs : SideCount.sides w i j = 2) :
    (0 : X) ∈ frontier (chamber (block i j)) := by
  refine origin_of_missing hn h ?_
  by_contra! he
  simp only [SideCount.sides, he.1, he.2, if_true] at hs
  split at hs <;> omega

end
end A401663.Plane
