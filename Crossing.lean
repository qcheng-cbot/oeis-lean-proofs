import ArcDef

/-!
# Crossing a regular point of a circle

At a point on exactly one circle, small inward and outward radial changes
give the two strict sign classes. This includes the outermost point of
a circle. No split into two sides at that point is needed.
-/

namespace A401663.Plane
open Set Filter Topology
noncomputable section
variable {n : ℕ} {S : Set (Fin n)} {i : Fin n} {x : X}

theorem other_signs_open (S : Set (Fin n)) (i : Fin n) :
    IsOpen {y | ∀ j : Fin n, j ≠ i →
      (j ∈ S → d j y < 1) ∧ (j ∉ S → 1 < d j y)} := by
  simp only [setOf_forall]
  refine isOpen_iInter_of_finite (fun j => isOpen_iInter_of_finite (fun _ => ?_))
  by_cases hj : j ∈ S
  · simpa [hj] using isOpen_lt (continuous_d j) (continuous_const (y := (1 : ℝ)))
  · simpa [hj] using isOpen_lt (continuous_const (y := (1 : ℝ))) (continuous_d j)

theorem cut_nonzero (hn : 2 ≤ n) (h : x ∈ cut S i) : x ≠ 0 := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  have h' : ∃ j : Fin n, j ≠ i := by
    by_cases e : a = i
    · exact ⟨b,by rw [← e]; simp [a,b]⟩
    · exact ⟨a,e⟩
  obtain ⟨j,hj⟩ := h'
  rintro rfl
  by_cases e : j ∈ S
  · simpa [d_zero] using (h.2 j hj).1 e
  · simpa [d_zero] using (h.2 j hj).2 e

lemma radial_eq (h : d i x = 1) (t : ℝ) :
    d i (t • x) - 1 = t * (t-1) * (x.1^2+x.2^2) := by
  have he : x.1^2+x.2^2 = L i x := by linarith [d_formula i x]
  have ht : L i (t • x) = t * L i x := by simpa using L_add i x 0 t 0
  rw [d_formula,ht,← he]
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem cut_closure (hn : 2 ≤ n) (h : x ∈ cut S i) : x ∈ closure (chamber S) := by
  let f : ℝ → X := fun t => t • x
  have cf : Continuous f := by unfold f; fun_prop
  have hf : Tendsto f (𝓝 1) (𝓝 x) := by
    simpa [f] using (cf.tendsto 1)
  have hother : ∀ᶠ t in 𝓝 (1 : ℝ), ∀ j : Fin n, j ≠ i →
      (j ∈ S → d j (f t) < 1) ∧ (j ∉ S → 1 < d j (f t)) :=
    hf.eventually ((other_signs_open S i).eventually_mem h.2)
  have pos : ∀ᶠ t in 𝓝 (1 : ℝ), 0 < t := lt_mem_nhds (by norm_num : (0:ℝ) < 1)
  have hx := pos_sq (cut_nonzero hn h)
  by_cases hi : i ∈ S
  · apply mem_closure_of_tendsto (hf.mono_left (nhdsWithin_le_nhds (s := Iio 1)))
    filter_upwards [hother.filter_mono nhdsWithin_le_nhds,
      pos.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht hp lt
    intro j
    by_cases e : j = i
    · subst j
      refine ⟨fun _ => ?_,fun a => (a hi).elim⟩
      change d i (t • x) < 1
      rw [← sub_neg,radial_eq h.1]
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hp (sub_neg.mpr lt)) hx
    exact ht j e
  · apply mem_closure_of_tendsto (hf.mono_left (nhdsWithin_le_nhds (s := Ioi 1)))
    filter_upwards [hother.filter_mono nhdsWithin_le_nhds,
      pos.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht hp lt
    intro j
    by_cases e : j = i
    · subst j
      refine ⟨fun a => (hi a).elim,fun _ => ?_⟩
      change 1 < d i (t • x)
      rw [← sub_pos,radial_eq h.1]
      exact mul_pos (mul_pos hp (sub_pos.mpr lt)) hx
    exact ht j e

theorem arc_eq_cut (hn : 2 ≤ n) (S : Set (Fin n)) (i : Fin n) :
    arc (chamber S) i = cut S i := by
  ext u
  constructor
  · rintro ⟨hu,he,ho⟩
    refine ⟨he,fun j hj => ⟨fun h => ?_,fun h => ?_⟩⟩
    · have sub : chamber S ⊆ {y | d j y ≤ 1} := fun _ hy => ((hy j).1 h).le
      exact lt_of_le_of_ne (closure_minimal sub (isClosed_le (continuous_d j) continuous_const)
        (frontier_subset_closure hu)) (ho j hj)
    · have sub : chamber S ⊆ {y | 1 ≤ d j y} := fun _ hy => ((hy j).2 h).le
      exact lt_of_le_of_ne (closure_minimal sub (isClosed_le continuous_const (continuous_d j))
        (frontier_subset_closure hu)) (ho j hj).symm
  · intro hu
    refine ⟨⟨cut_closure hn hu,fun h => chamber_subset S (interior_subset h) i hu.1⟩,hu.1,?_⟩
    intro j hj
    by_cases e : j ∈ S
    · exact ((hu.2 j hj).1 e).ne
    exact ((hu.2 j hj).2 e).ne'

theorem flip_of_cut (hn : 2 ≤ n) (h : (cut S i).Nonempty) :
    (chamber (flipAt S i)).Nonempty := by
  obtain ⟨u,hu⟩ := h
  have h' : u ∈ cut (flipAt S i) i := by
    refine ⟨hu.1,fun j hj => ?_⟩
    simpa only [mem_flipAt_ne S hj] using hu.2 j hj
  exact (mem_closure_iff.mp (cut_closure hn h') univ isOpen_univ (mem_univ _)).mono
    inter_subset_right

end
end A401663.Plane
