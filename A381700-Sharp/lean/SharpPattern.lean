import SharpCheck
import SharpFamily

/-! Recognition of the candidate equality cases by the 21 states 0 to 20. -/
namespace A381700.Sharp

def width (p : ℕ) := 10^(22-p)

/-- After matching p places, the unread number v can finish the pattern
either at the earliest opportunity or by adding more whole blocks. -/
def Matches (p v : ℕ) : Prop :=
  p < 20 ∧ (v = target p ∨ ∃ t, v = target p + width p * copies t)

theorem matches_start (v : ℕ) : Matches 0 v ↔ ∃ t, v = copies (t+1) := by
  constructor
  · rintro ⟨_, h|⟨t,h⟩⟩
    · exact ⟨0,h⟩
    · refine ⟨t+1,?_⟩
      rw [copies, copies.eq_2 t] -- expand two blocks
      rw [h, show target 0 = 4163958700041639587 by decide, show width 0 = 10^22 by decide]
      ring
  · rintro ⟨t,rfl⟩
    refine ⟨by decide,?_⟩
    cases t with
    | zero => exact .inl rfl
    | succ t =>
      right
      refine ⟨t,?_⟩
      rw [copies, copies.eq_2 t, show target 0 = 4163958700041639587 by decide,
        show width 0 = 10^22 by decide]
      ring

theorem places (p : ℕ) (hp : p < 19) :
    target p = target p % 10 + 10*target (p+1) ∧ width p = 10*width (p+1) := by
  have h : ∀ i : Fin 19, target i.val = target i.val % 10 + 10*target (i.val+1) ∧
      width i.val = 10*width (i.val+1) := by decide
  exact h ⟨p,hp⟩

theorem matches_19 {d v : ℕ} (hd : d < 10) (hu : 0 < d + 10*v) :
    Matches 19 (d+10*v) ↔ d = 0 ∧ Matches 9 v := by
  have h1 : target 19 = 0 := by decide
  have h2 : width 19 = 1000 := by decide
  have h3 : target 9 = 4163958700 := by decide
  have h4 : width 9 = 10000000000000 := by decide
  unfold Matches
  rw [h1,h2,h3,h4]
  constructor
  · rintro ⟨_,he|⟨t,he⟩⟩
    · omega
    refine ⟨by omega,by decide,?_⟩
    cases t with
    | zero => rw [copies] at he; left; omega
    | succ t => rw [copies] at he; right; exact ⟨t,by omega⟩
  · rintro ⟨rfl,_,he|⟨t,he⟩⟩
    · exact ⟨by decide,.inr ⟨0,by rw [copies]; omega⟩⟩
    · exact ⟨by decide,.inr ⟨t+1,by rw [copies]; omega⟩⟩

theorem matches_step {p d v : ℕ} (hd : d < 10) (hu : 0 < d+10*v) :
    Matches p (d+10*v) ↔ Matches (nextPos p d) v := by
  have dead : ¬Matches 20 v := fun h => absurd h.1 (by decide)
  unfold nextPos
  by_cases hp : p < 20
  · rw [if_pos hp]
    by_cases hq : p = 19
    · subst p
      rw [matches_19 hd hu, show target 19 = 0 by decide]
      by_cases hz : d = 0 <;> simp [hz,dead]
    have h19 : p < 19 := by omega
    obtain ⟨h1,h2⟩ := places p h19
    have hm : target p % 10 < 10 := by omega
    by_cases hx : d = target p % 10
    · rw [if_pos hx,if_neg hq]
      constructor
      · rintro ⟨_,h|⟨t,h⟩⟩
        · exact ⟨by omega,.inl (by omega)⟩
        · rw [h2,Nat.mul_assoc] at h
          exact ⟨by omega,.inr ⟨t,by omega⟩⟩
      · rintro ⟨_,h|⟨t,h⟩⟩
        · exact ⟨hp,.inl (by omega)⟩
        · exact ⟨hp,.inr ⟨t,by rw [h2,Nat.mul_assoc]; omega⟩⟩
    · rw [if_neg hx]
      constructor
      · rintro ⟨_,h|⟨t,h⟩⟩
        · omega
        · rw [h2,Nat.mul_assoc] at h; omega
      · exact fun h => (dead h).elim
  · rw [if_neg hp]
    exact iff_of_false (fun h => hp h.1) dead

theorem matches_end : Matches 19 0 := ⟨by decide, .inl rfl⟩

end A381700.Sharp
