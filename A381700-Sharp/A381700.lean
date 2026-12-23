import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform bounds on digit-covering multipliers

The main result `A381700.bounded` answers the question asked by
Charles R Greathouse IV in OEIS A381700 (24 April 2025).
The statement uses lists only to test digit membership, ignoring multiplicity.
-/

namespace A381700

/-- A multiplier containing a decimal digit greater than 1. -/
abbrev Good (k : ℕ) : Prop := ∃ d ∈ Nat.digits 10 k, 1 < d

/-- The condition imposed on k in the definition of A381700. -/
abbrev Eligible (n k : ℕ) : Prop :=
  0 < k ∧ Good k ∧ Nat.digits 10 n ⊆ Nat.digits 10 (k * n)

/-- For n > 0, this says that b(n) = a(n)/n is k. -/
def Least (n k : ℕ) : Prop :=
  Eligible n k ∧ ∀ j, Eligible n j → k ≤ j

/-- Find the first power of r at least x. -/
theorem scale {r x : ℕ} (hr : 1 < r) (hx : 0 < x) :
    ∃ t : ℕ, x ≤ r^t ∧ r^t < r * x := by
  have h : ∃ t : ℕ, x ≤ r^t :=
    ⟨x, Nat.le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_left hr x)⟩
  refine ⟨Nat.find h, Nat.find_spec h, ?_⟩
  cases e : Nat.find h with
  | zero =>
    rw [pow_zero]
    exact lt_of_lt_of_le hr (by simpa using Nat.mul_le_mul_left r hx)
  | succ t =>
    have hsmall : r^t < x := Nat.lt_of_not_ge (Nat.find_min h (by omega))
    rw [pow_succ, Nat.mul_comm]
    exact Nat.mul_lt_mul_of_pos_left hsmall (by omega)

/-- Multiplying the ceiling of x/n by n overshoots x by less than n. -/
theorem ceiling {n : ℕ} (hn : 0 < n) (x : ℕ) :
    ∃ m : ℕ, x ≤ m*n ∧ m*n < x+n := by
  let y := x + n - 1
  refine ⟨y / n, ?_⟩
  rw [Nat.mul_comm]
  have h := Nat.div_add_mod y n
  have h' := Nat.mod_lt y hn
  dsimp [y] at *
  omega

/-- Removing t low-order digits can only shrink the set of digits. -/
theorem digits_div_pow {r : ℕ} (hr : 1 < r) (x t : ℕ) :
    Nat.digits r (x / r^t) ⊆ Nat.digits r x := by
  induction t generalizing x with
  | zero => simp
  | succ t ih =>
    by_cases h : x = 0
    · simp [h]
    rw [pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul,
      Nat.digits_eq_cons_digits_div hr h]
    exact List.subset_cons_of_subset _ (ih _)

/-- All digits of a leading block occur in the whole number. -/
theorem block_subset {r p x t : ℕ} (hr : 1 < r)
    (lo : p * r^t ≤ x) (hi : x < (p + 1) * r^t) :
    Nat.digits r p ⊆ Nat.digits r x := by
  have h := digits_div_pow hr x t
  rw [Nat.div_eq_of_lt_le lo hi] at h
  exact h

/-- A prescribed leading block and an arbitrary congruence condition on the multiplier. -/
theorem progression {r n p q c : ℕ}
    (hr : 1 < r) (hn : 0 < n) (hp : 0 < p) (hc : c < q) :
    ∃ k t : ℕ, 0 < k ∧ k < r*q*p + q ∧ k % q = c ∧ k*n / r^t = p := by
  obtain ⟨t,ht,ht'⟩ := scale hr (Nat.mul_pos (show 0 < q by omega) hn)
  obtain ⟨m,hm,hm'⟩ := ceiling hn (p * r^t)
  let d := (q + c - m % q) % q
  have hq : 0 < q := by omega
  have hd : d < q := Nat.mod_lt _ hq
  have hmpos : 0 < m := by
    have : 0 < m*n := lt_of_lt_of_le (by positivity) hm
    exact Nat.pos_of_mul_pos_right this
  have hmlt : m ≤ r*q*p := by
    have hu : p * r^t < r*q*p*n := by
      calc
        _ < p * (r * (q*n)) := Nat.mul_lt_mul_of_pos_left ht' hp
        _ = _ := by ring
    apply Nat.le_of_lt_succ
    apply Nat.lt_of_mul_lt_mul_right (a := n)
    rw [Nat.succ_mul]
    omega
  refine ⟨m + d, t, by omega, by omega, ?_, ?_⟩
  · have hmod : m % q < q := Nat.mod_lt _ hq
    dsimp [d]
    rw [Nat.add_mod_mod, ← Nat.mod_add_mod,
      show m % q + (q + c - m % q) = q + c by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt hc]
  · apply Nat.div_eq_of_lt_le
    · rw [Nat.add_mul]
      omega
    · have hu : d*n + n ≤ q*n := by
        simpa [Nat.add_mul] using Nat.mul_le_mul_right n hd
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      omega

/-- The first two decimal digits already certify this whole interval. -/
lemma good_interval {k : ℕ} (lo : 1200000000 ≤ k) (hi : k < 3800000000) :
    Good k := by
  have aux : ∀ i : Fin 38, 12 ≤ i.val → Good i := by decide
  let j : Fin 38 := ⟨k / 10^8, by norm_num; omega⟩
  obtain ⟨d, hd, hd'⟩ := aux j (by dsimp [j]; omega)
  exact ⟨d, digits_div_pow (by decide : 1 < 10) k 8 hd, hd'⟩

abbrev Pandigital (x : ℕ) : Prop := ∀ d : Fin 10, d.val ∈ Nat.digits 10 x

lemma pandigital_block {p x t : ℕ} (hp : Pandigital p)
    (lo : p * 10^t ≤ x) (hi : x < (p + 1) * 10^t) : Pandigital x :=
  fun d => block_subset (by decide) lo hi (hp d)

/-- A bounded multiplier can in fact be chosen with a pandigital product. -/
theorem pandigital_multiple {n : ℕ} (hn : 0 < n) :
    ∃ k : ℕ, 0 < k ∧ k ≤ 10234567890 ∧ Good k ∧ Pandigital (k*n) := by
  obtain ⟨t,ht,ht'⟩ := scale (by decide : 1 < 10) hn
  by_cases h : 10^t < 3*n
  · obtain ⟨m,hm,hm'⟩ := ceiling hn (1234567890 * 10^t)
    have lo : 1234567890 ≤ m :=
      Nat.le_of_mul_le_mul_right (by omega) hn
    have hi : m < 3800000000 := Nat.lt_of_mul_lt_mul_right (a := n) (by omega)
    refine ⟨m, by omega, by omega, good_interval (by omega) hi,
      pandigital_block (by decide : Pandigital 1234567890) hm ?_⟩
    omega
  · obtain ⟨m,hm,hm'⟩ := ceiling hn (1023456789 * 10^t)
    have lo : 1023456789 ≤ m :=
      Nat.le_of_mul_le_mul_right (by omega) hn
    have hi : m ≤ 10234567890 := Nat.le_of_lt_succ
      (Nat.lt_of_mul_lt_mul_right (a := n) (by omega))
    have hchoose : ∃ k, m ≤ k ∧ k ≤ m+2 ∧ k ≤ 10234567890 ∧ Good k := by
      by_cases he : 10234567888 < m
      · exact ⟨10234567890, hi, by omega, by omega, by decide⟩
      · let k := if m % 10 < 2 then m+2 else m
        have hu : m ≤ k ∧ k ≤ m+2 ∧ 1 < k % 10 := by
          dsimp [k]
          split <;> omega
        refine ⟨k, hu.1, hu.2.1, by omega, k%10, ?_, hu.2.2⟩
        rw [Nat.digits_eq_cons_digits_div (by decide) (by omega : k ≠ 0)]
        exact List.mem_cons_self
    obtain ⟨k,hk,hk',hk'',hg⟩ := hchoose
    refine ⟨k, by omega, hk'', hg, pandigital_block (by decide : Pandigital 1023456789)
      (le_trans hm (Nat.mul_le_mul_right n hk)) ?_⟩
    have hkn := Nat.mul_le_mul_right n hk'
    rw [Nat.add_mul] at hkn
    omega

/-- The least multiplier in OEIS A381700 exists and is universally bounded. -/
theorem bounded {n : ℕ} (hn : 0 < n) :
    ∃ k, Least n k ∧ k ≤ 10234567890 := by
  obtain ⟨k,hk,hu,hg,hp⟩ := pandigital_multiple hn
  have hk' : Eligible n k :=
    ⟨hk, hg, fun {d} hd => hp ⟨d, Nat.digits_lt_base (by decide) hd⟩⟩
  have ex : ∃ m, Eligible n m := ⟨k,hk'⟩
  exact ⟨Nat.find ex, ⟨Nat.find_spec ex, fun _ h => Nat.find_min' ex h⟩,
    le_trans (Nat.find_min' ex hk') hu⟩

lemma least_of_check {n k : ℕ} (good : Eligible n k)
    (below : ∀ j : Fin k, ¬ Eligible n j) : Least n k :=
  ⟨good, fun j hj => Nat.le_of_not_lt (fun h => below ⟨j,h⟩ hj)⟩

/- The example cited in the 24 April 2025 comment, with its corrected value. -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 5000 in
theorem example_270 : Least 42941736805 270 :=
  least_of_check (by decide) (by decide +kernel)

/- Another exact value, giving a lower bound for any universal constant. -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 5000 in
theorem example_1112 : Least 10782864953 1112 :=
  least_of_check (by decide) (by decide +kernel)

end A381700
