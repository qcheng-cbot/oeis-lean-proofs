import SharpResult
import AllSuffixes

/-!
The sharp bound and its equality cases for OEIS A381700/A381946.
The finite calculation uses Lean's standard native_decide mechanism.
See SharpResult.lean for the kernel-only implications and lower bound.
-/
namespace A381700.Sharp

theorem upper {n : ℕ} (hn : 0 < n) :
    ∃ k, Least n k ∧ k ≤ 2332 := upper_of checked hn

theorem optimal (B : ℕ) :
    (∀ n : ℕ, 0 < n → ∃ k, Least n k ∧ k ≤ B) ↔ 2332 ≤ B :=
  optimal_of checked B

/-- The set of least multipliers has a largest element, namely 2332. -/
theorem maximum :
    IsGreatest {k : ℕ | ∃ n : ℕ, 0 < n ∧ Least n k} 2332 := by
  refine ⟨⟨4163958700041639587, by decide, example_2332⟩, ?_⟩
  rintro k ⟨n, hn, hk⟩
  obtain ⟨m, hm, hle⟩ := upper hn
  exact le_trans (hk.2 m hm.1) hle

theorem equality_cases {n : ℕ} (hn : 0 < n) :
    Least n 2332 ↔ ∃ t, n = copies (t+1) := classify_of checked hn

/-- The smallest input whose least admissible multiplier is the maximum. -/
theorem first_equality :
    IsLeast {n : ℕ | 0 < n ∧ Least n 2332} 4163958700041639587 := by
  refine ⟨⟨by decide, example_2332⟩, ?_⟩
  intro n hn
  obtain ⟨t, rfl⟩ := (equality_cases hn.1).mp hn.2
  have h : copies 1 = 4163958700041639587 := by decide
  rw [← h]
  exact copies_grow.monotone (by omega)

#print axioms checked
#print axioms upper
#print axioms optimal
#print axioms maximum
#print axioms equality_cases
#print axioms first_equality
end A381700.Sharp
