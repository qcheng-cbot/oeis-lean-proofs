import SharpSearch

/-!
The final consequences of the finite calculation. These implications,
the example and the infinite family require no trust in native evaluation.
The file A381700Sharp.lean will supply the finite result.
-/
namespace A381700.Sharp

/-- Every input has a least admissible multiplier at most 2332. -/
theorem upper_of (c : FiniteResult) {n : ℕ} (hn : 0 < n) :
    ∃ k, Least n k ∧ k ≤ 2332 := by
  rcases sound c hn with ⟨k,hk,h⟩|⟨t,rfl⟩
  · have hex : ∃ i, Eligible n i := ⟨k,h⟩
    refine ⟨Nat.find hex, ⟨Nat.find_spec hex, fun _ hi => Nat.find_min' hex hi⟩, ?_⟩
    exact le_trans (Nat.find_min' hex h) (by omega)
  · exact ⟨2332,family t,le_rfl⟩

theorem classify_of (c : FiniteResult) {n : ℕ} (hn : 0 < n) :
    Least n 2332 ↔ ∃ t, n = copies (t+1) := by
  constructor
  · intro h
    rcases sound c hn with ⟨k,hk,h'⟩|e
    · have hlow := h.2 k h'
      omega
    · exact e
  · rintro ⟨t,rfl⟩
    exact family t

/-- A bound on the least multiplier works exactly when it is at least 2332. -/
theorem optimal_of (c : FiniteResult) (B : ℕ) :
    (∀ n : ℕ, 0 < n → ∃ k, Least n k ∧ k ≤ B) ↔ 2332 ≤ B := by
  constructor
  · intro h
    obtain ⟨k,hk,hB⟩ := h 4163958700041639587 (by decide)
    exact le_trans (example_2332.2 k hk.1) hB
  · intro h n hn
    obtain ⟨k,hk,hB⟩ := upper_of c hn
    exact ⟨k,hk,le_trans hB h⟩

#print axioms sound
#print axioms family
#print axioms optimal_of
#print axioms classify_of
end A381700.Sharp
