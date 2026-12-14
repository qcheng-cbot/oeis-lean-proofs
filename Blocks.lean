import BlockDef
import Faces

/-!
# Realizable incidence patterns of the planar arrangement

An interior point determines a short interval on the universal cover.
Take the minimum and maximum among its finitely many included directions.
Conversely every admissible pair is obtained by allowing both endpoints
to vary inside the adjacent gaps. The strict margins exclude all circles.
-/

namespace A401663
open Real Polar
open scoped Classical
noncomputable section
variable {n : ℕ}

/-- A short block determines its ordered endpoints even when it is the
entire set of directions. -/
theorem block_unique {i j u v : Fin n} (h : w i j < π) (g : w u v < π)
    (eq : block i j = block u v) : i = u ∧ j = v := by
  have left (a b : Fin n) : a ∈ block a b :=
    show w a a ≤ w a b by rw [diag]; exact (spec a b).2.1
  have right (a b : Fin n) : b ∈ block a b := show w a b ≤ w a b from le_rfl
  have e : i = u := by
    have hi : w u i ≤ w u v := show i ∈ block u v from eq ▸ left i j
    have hu : w i u ≤ w i j := show u ∈ block i j from eq.symm ▸ left u v
    by_contra hne
    rcases opp i u hne with ⟨_,_,c⟩|⟨_,_,c⟩ <;> linarith
  subst u
  have hj : w i j ≤ w i v := show j ∈ block i v from eq ▸ right i j
  have hv : w i v ≤ w i j := show v ∈ block i j from eq.symm ▸ right i v
  exact ⟨rfl,row i (le_antisymm hj hv)⟩

private def included (s t : ℝ) (a : Fin n) : Prop :=
  ∃ k : ℤ, s < a.val + k*(2*π) ∧ a.val + k*(2*π) < t

/-- All directions in a nonempty interval of width less than π form
a unique short block. -/
private theorem interval_block {s t : ℝ} (h : t-s < π)
    (he : ∃ a : Fin n, included s t a) :
    ∃ i j : Fin n, w i j < π ∧ {k : Fin n | included s t k} = block i j := by
  let I := Finset.univ.filter (fun a : Fin n => included s t a)
  have hI (a : Fin n) : a ∈ I ↔ included s t a := by simp [I]
  let m (a : Fin n) : ℤ := if e : included s t a then Classical.choose e else 0
  let f (a : Fin n) : ℝ := a.val + m a*(2*π)
  have hf (a : Fin n) (ha : a ∈ I) : s < f a ∧ f a < t := by
    have e := (hI a).mp ha
    simp only [f,m,dif_pos e]
    exact Classical.choose_spec e
  have ne : I.Nonempty := he.imp fun a ha => (hI a).mpr ha
  obtain ⟨i,hi,mn⟩ := Finset.exists_min_image I f ne
  obtain ⟨j,hj,mx⟩ := Finset.exists_max_image I f ne
  obtain ⟨l,_⟩ := hf i hi
  obtain ⟨_,r⟩ := hf j hj
  have lift (a : Fin n) (ha : a ∈ I) : w i a = f a - f i := by
    apply eq_of_lift _ (sub_nonneg.mpr (mn a ha)) (by linarith [mx a ha,pi_pos])
    exact ⟨m a - m i,by unfold f; push_cast; ring⟩
  refine ⟨i,j,by rw [lift j hj]; linarith,?_⟩
  ext a
  change included s t a ↔ w i a ≤ w i j
  rw [lift j hj]
  constructor
  · intro e
    have ha := (hI a).mpr e
    rw [lift a ha]
    exact sub_le_sub_right (mx a ha) _
  · intro e
    obtain ⟨⟨k,hk⟩,h0,_⟩ := spec i a
    refine ⟨k+m i,?_,?_⟩ <;> rw [Int.cast_add] <;> unfold f at * <;> linarith

/-- The inside pattern of a nonexterior point. No regularity hypothesis
is needed, since inclusion means strict inclusion. -/
theorem block_of_polar {r φ : ℝ} (hr : 0 < r) (ht : r < 2)
    (he : ∃ i : Fin n, sqDist (polar r φ) (polar 1 i.val) < 1) :
    ∃ i j : Fin n, w i j < π ∧
      {k : Fin n | sqDist (polar r φ) (polar 1 k.val) < 1} = block i j := by
  have eq (k : Fin n) : sqDist (polar r φ) (polar 1 k.val) < 1 ↔
      included (st r φ).1 (st r φ).2 k := interval_iff hr ht _ _
  simp only [eq] at he ⊢
  exact interval_block (width hr ht φ).2 he

/-- A lift in the closed interval of an interior chart point lies
strictly between the chart endpoints, inside the desired block. -/
private theorem clip (hn : 2 ≤ n) {i j k : Fin n} {s t x : ℝ}
    (hs : -before i < s) (hs' : s < 0) (ht : w i j < t)
    (ht' : t < w i j + after j) (hp : t-s < π)
    (hx : Lift i k x) (lo : s ≤ x) (hi : x ≤ t) :
    0 ≤ x ∧ x ≤ w i j ∧ w i k = x := by
  obtain ⟨p,hp'⟩ := hx
  have h0 : 0 ≤ x := by
    by_contra! hx'
    have e : w k i = -x := eq_of_lift ⟨-p,by push_cast; linarith⟩
      (by linarith) (by linarith [(spec i j).2.1,pi_pos])
    have lb : before i ≤ w k i :=
      (gap_spec hn _ (col i) (fun z => (spec z i).2.1)).2.2 k (by linarith)
    linarith
  have h1 : x ≤ w i j := by
    by_contra! hx'
    obtain ⟨q,hq⟩ := (spec i j).1
    have e : w j k = x - w i j := eq_of_lift ⟨p-q,by push_cast; linarith⟩
      (by linarith) (by linarith [(spec i j).2.1,pi_pos])
    have lb : after j ≤ w j k :=
      (gap_spec hn _ (row j) (fun z => (spec j z).2.1)).2.2 k (by linarith)
    linarith
  exact ⟨h0,h1,eq_of_lift ⟨p,hp'⟩ h0 (by linarith [pi_pos])⟩

theorem block_realized (hn : 2 ≤ n) {i j : Fin n} (h : w i j < π) :
    ∃ p : ℝ × ℝ, (∀ k : Fin n, sqDist p (polar 1 k.val) ≠ 1) ∧
      {k : Fin n | sqDist p (polar 1 k.val) < 1} = block i j := by
  obtain ⟨⟨s,t⟩,hz⟩ := (region_iff hn i j).mpr h
  have hs : -before i < s := hz.1.1.1
  have hs' : s < 0 := hz.1.1.2
  have ht : w i j < t := hz.1.2.1
  have ht' : t < w i j + after j := hz.1.2.2
  have hp : t - s < π := hz.2
  have wp : t+i.val - (s+i.val : ℝ) < π := by linarith
  have st' : s+i.val < (t+i.val : ℝ) := by linarith [(spec i j).2.1]
  have key (k : Fin n) (m : ℤ)
      (h0 : s + i.val ≤ k.val + m*(2*π)) (h1 : k.val + m*(2*π) ≤ t + i.val) :
      0 ≤ (k.val : ℝ) + m*(2*π) - i.val ∧ k.val + m*(2*π) - i.val ≤ w i j ∧
        w i k = k.val + m*(2*π) - i.val := by
    exact clip hn hs hs' ht ht' hp ⟨m,by ring⟩ (by linarith) (by linarith)
  refine ⟨polar (back (s+i.val) (t+i.val)).1 (back (s+i.val) (t+i.val)).2,?_,?_⟩
  · intro k e
    obtain ⟨m,hm|hm⟩ := (chart_boundary st' wp _).mp e
    · have a := (key k m (by linarith) (by linarith)).1
      linarith
    · have a := (key k m (by linarith) (by linarith)).2.1
      linarith
  · ext k
    simp only [Set.mem_setOf_eq,chart_inside st' wp,block]
    constructor
    · rintro ⟨m,l,r⟩
      obtain ⟨_,b,e⟩ := key k m l.le r.le
      exact e.le.trans b
    · intro hk
      obtain ⟨⟨m,hm⟩,h0,_⟩ := spec i k
      exact ⟨m,by linarith,by linarith⟩

end
end A401663
