import Blocks
import Plane
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# A bijection between bounded planar faces and angular blocks

The bounded faces are the bounded connected components of the complement
of the actual circles in the plane. The count here makes no assumptions
about how the sides of a face are defined: a separate lemma identifies
that count at each block.
-/

namespace A401663.Plane
open Real Polar
open scoped Classical
noncomputable section
variable {n : ℕ}

/-- Polar coordinates for any point strictly inside at least one disk. -/
theorem polar_exists {x : X} (he : ∃ i : Fin n, d i x < 1) :
    ∃ r φ : ℝ, 0 < r ∧ r < 2 ∧ x = polar r φ := by
  obtain ⟨i,hi⟩ := he
  let z := Complex.mk x.1 x.2
  have eq : polar ‖z‖ z.arg = x :=
    Prod.ext (Complex.norm_mul_cos_arg z) (Complex.norm_mul_sin_arg z)
  have h0 : 0 < ‖z‖ := by
    by_contra! h
    rw [← eq,le_antisymm h (norm_nonneg _),show polar 0 z.arg = 0 by simp [polar],
      d_zero] at hi
    exact lt_irrefl _ hi
  rw [← eq] at hi
  have hu := (inside_iff h0 z.arg i.val).mp hi
  exact ⟨_,_,h0,by linarith [cos_le_one (z.arg - i.val)],eq.symm⟩

/-- This includes the exterior sign pattern. -/
theorem feasible_iff (hn : 2 ≤ n) {S : Set (Fin n)} :
    Feasible S ↔ (chamber S).Nonempty := by
  constructor
  · rintro (rfl|⟨i,j,hij,rfl⟩)
    · exact exterior_nonempty n
    · obtain ⟨p,hp,eq⟩ := block_realized hn hij
      rw [← eq]
      refine ⟨p,fun i => ⟨fun h => h,fun h => ?_⟩⟩
      exact lt_of_le_of_ne (le_of_not_gt h) (hp i).symm
  · rintro ⟨x,hx⟩
    rcases S.eq_empty_or_nonempty with h|⟨i,hi⟩
    · exact .inl h
    have he : ∃ k : Fin n, d k x < 1 := ⟨i,(hx i).1 hi⟩
    obtain ⟨r,φ,hr,ht,rfl⟩ := polar_exists he
    obtain ⟨a,b,hab,e⟩ := block_of_polar (n:=n) (φ:=φ) hr ht he
    refine .inr ⟨a,b,hab,?_⟩
    rw [← e]
    exact Set.ext fun k => chamber_mem hx

theorem chamber_block_nonempty (hn : 2 ≤ n) {i j : Fin n} (h : w i j < π) :
    (chamber (block i j)).Nonempty :=
  (feasible_iff hn).mp (.inr ⟨i,j,h,rfl⟩)

theorem block_nonempty (i j : Fin n) : (block i j).Nonempty :=
  ⟨j,show w i j ≤ w i j from le_rfl⟩

theorem chamber_inj {S R : Set (Fin n)} (h : (chamber S).Nonempty)
    (e : chamber S = chamber R) : S = R := by
  obtain ⟨x,hx⟩ := h
  have hy : x ∈ chamber R := e ▸ hx
  exact Set.ext fun _ => (chamber_mem hx).trans (chamber_mem hy).symm

theorem face_block (hn : 2 ≤ n) {i j : Fin n} (h : w i j < π) :
    IsFace n (chamber (block i j)) :=
  face_iff.mpr ⟨chamber_block_nonempty hn h,_,block_nonempty i j,rfl⟩

theorem block_for_face (hn : 2 ≤ n) {F : Set X} (h : IsFace n F) :
    ∃ i j : Fin n, w i j < π ∧ chamber (block i j) = F := by
  obtain ⟨hne,S,hs,rfl⟩ := face_iff.mp h
  obtain ⟨i,j,hij,rfl⟩ := ((feasible_iff hn).mpr hne).resolve_left hs.ne_empty
  exact ⟨i,j,hij,rfl⟩

/-- Short blocks and bounded planar faces are in bijection. The
bijection also preserves any pair of matching properties. -/
def patternEquiv (hn : 2 ≤ n) (P : Fin n → Fin n → Prop) (Q : Set X → Prop)
    (hm : ∀ i j : Fin n, w i j < π → (P i j ↔ Q (chamber (block i j)))) :
    {p : Fin n × Fin n // w p.1 p.2 < π ∧ P p.1 p.2} ≃
      {F : Set X // IsFace n F ∧ Q F} := by
  let f : {p : Fin n × Fin n // w p.1 p.2 < π ∧ P p.1 p.2} →
      {F : Set X // IsFace n F ∧ Q F} := fun p =>
    ⟨chamber (block p.val.1 p.val.2),face_block hn p.property.1,
      (hm _ _ p.property.1).mp p.property.2⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro a b eq
    have e := chamber_inj (chamber_block_nonempty hn a.property.1)
      (R:=block b.val.1 b.val.2) (congrArg Subtype.val eq)
    obtain ⟨l,r⟩ := block_unique a.property.1 b.property.1 e
    exact Subtype.ext (Prod.ext l r)
  · rintro ⟨F,hF,hk⟩
    obtain ⟨i,j,hij,rfl⟩ := block_for_face hn hF
    exact ⟨⟨(i,j),hij,(hm _ _ hij).mpr hk⟩,rfl⟩

/-- The same bijection restricts to any fixed side count. -/
def faceEquiv (hn : 2 ≤ n) (sides : Set X → ℕ)
    (hs : ∀ i j : Fin n, w i j < π →
      sides (chamber (block i j)) = SideCount.sides w i j) (k : ℕ) :
    {p : Fin n × Fin n // w p.1 p.2 < π ∧ SideCount.sides w p.1 p.2 = k} ≃
      {F : Set X // IsFace n F ∧ sides F = k} :=
  patternEquiv hn (fun i j => SideCount.sides w i j = k) (fun F => sides F = k)
    fun i j h => by dsimp only; rw [hs i j h]

theorem census (hn : 2 ≤ n) (sides : Set X → ℕ)
    (hs : ∀ i j : Fin n, w i j < π →
      sides (chamber (block i j)) = SideCount.sides w i j) (k : ℕ) :
    Nat.card {F : Set X // IsFace n F ∧ sides F = k} = T n k := by
  rw [← Nat.card_congr (faceEquiv hn sides hs k),Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  rfl

open Finset in
/-- The total number of bounded faces, without a side constraint. -/
theorem total_faces (hn : 2 ≤ n) :
    Nat.card {F : Set X // IsFace n F} = n * (n+1) / 2 := by
  have e := patternEquiv hn (fun _ _ => True) (fun _ => True) (fun _ _ _ => Iff.rfl)
  simp only [and_true] at e
  rw [← Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_subtype,card_filter,
    Fintype.sum_prod_type]
  let b (i j : Fin n) : ℕ := if w i j < π then 1 else 0
  have sw (i j : Fin n) : b i j + b j i = 1 + (if i = j then 1 else 0) := by
    by_cases h : i = j
    · subst j; simp [b,diag,pi_pos]
    · rcases opp i j h with ⟨_,l,r⟩|⟨_,l,r⟩ <;> simp [b,h,l,r.not_gt]
  have tot := sum_congr (s₁ := (univ : Finset (Fin n))) rfl (fun i _ =>
    sum_congr (s₁ := (univ : Finset (Fin n))) rfl (fun j _ => sw i j))
  simp only [sum_add_distrib] at tot
  have swap : (∑ i, ∑ j, b j i) = ∑ i, ∑ j, b i j := sum_comm
  rw [swap,← two_mul] at tot
  have count : 2 * (∑ i, ∑ j, b i j) = n * (n+1) := by
    simpa [mul_add] using tot
  rw [← count]
  exact (Nat.mul_div_cancel_left _ (by decide : 0 < 2)).symm

end
end A401663.Plane
