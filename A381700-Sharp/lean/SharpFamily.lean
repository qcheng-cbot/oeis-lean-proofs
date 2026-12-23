import SharpExamples

/-! Infinitely many exact examples, without the large upper-bound calculation. -/
namespace A381700.Sharp

/-- `copies t` consists of t+1 copies of 00041639587,
omitting leading zeros in the most significant copy. -/
def copies : ℕ → ℕ
  | 0 => 41639587
  | t+1 => 41639587 + 10^11 * copies t

theorem copies_pos (t : ℕ) : 0 < copies t := by
  cases t <;> rw [copies] <;> omega

theorem copies_grow : StrictMono copies := by
  apply strictMono_nat_of_lt_succ
  intro t
  rw [copies]
  omega

def blockList (k : ℕ) : List ℕ :=
  let u := Nat.digits 10 (k*41639587)
  u ++ List.replicate (11-u.length) 0

theorem copies_digits {k : ℕ} (hk : 0 < k) (hb : k ≤ 2332) (t : ℕ) :
    Nat.digits 10 (k*copies (t+1)) =
    blockList k ++ Nat.digits 10 (k*copies t) := by
  have hlen : (Nat.digits 10 (k * 41639587)).length ≤ 11 :=
    (Nat.digits_length_le_iff (by decide : 1 < 10) _).mpr (by omega)
  rw [copies, show k*(41639587+10^11*copies t) =
      k*41639587 + 10^11*(k*copies t) by ring]
  unfold blockList
  dsimp only
  rw [Nat.digits_append_zeroes_append_digits (by decide) (Nat.mul_pos hk (copies_pos t)),
      Nat.add_sub_of_le hlen]

theorem copies_set {k : ℕ} (hk : 0 < k) (hb : k ≤ 2332) (t j : ℕ) :
    j ∈ Nat.digits 10 (k*copies (t+1)) ↔ j ∈ Nat.digits 10 (k*copies 1) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [copies_digits hk hb (t+1), List.mem_append, ih]
    rw [copies_digits hk hb 0, List.mem_append]
    simp only [← or_assoc, or_self]

theorem eligible_copies {k : ℕ} (hk : 0 < k) (hb : k ≤ 2332) (t : ℕ) :
    Eligible (copies (t+1)) k ↔ Eligible (copies 1) k := by
  have same : ∀ j, j ∈ Nat.digits 10 (copies (t+1)) ↔ j ∈ Nat.digits 10 (copies 1) :=
    fun j => by simpa using copies_set (k:=1) (by decide) (by decide) t j
  constructor
  · rintro ⟨hp,hg,h⟩
    exact ⟨hp,hg, fun {j} hj => (copies_set hk hb t j).mp (h ((same j).mpr hj))⟩
  · rintro ⟨hp,hg,h⟩
    exact ⟨hp,hg, fun {j} hj => (copies_set hk hb t j).mpr (h ((same j).mp hj))⟩

/-- Starting with two copies, 2332 is always the least multiplier. -/
theorem family (t : ℕ) : Least (copies (t+1)) 2332 := by
  have witness : Least (copies 1) 2332 := example_2332
  refine ⟨(eligible_copies (by decide) (by decide) t).mpr witness.1, ?_⟩
  intro k hk
  by_cases h : k ≤ 2332
  · exact witness.2 k ((eligible_copies hk.1 h t).mp hk)
  · omega

#print axioms family
end A381700.Sharp
