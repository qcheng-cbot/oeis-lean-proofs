import A390875
import A396967

/-!
# Worked examples from the two sequence papers

The triangle example is checked via explicit consecutive states, so
kernel reduction never needs to expand 37 nested unrestricted updates.
Residue failures give both the missing prime and the introduced prime.
-/

namespace A396967

/-- The optional lower bound on the test variable does not affect P(k). -/
theorem residue_iff_large (k : ℕ) :
    residueProperty k ↔ ∀ s, k ≤ s → 0 < s → Supported s k →
      ¬ Supported k (s % k) → Supported (s % k) k := by
  refine ⟨fun h s _ => h s,fun h s hs hu hm => ?_⟩
  rcases lt_or_ge s k with lt|ge
  · rwa [Nat.mod_eq_of_lt lt]
  · exact h s ge hs hu hm

private lemma from_dvd {s k : ℕ} (h : s ∣ k) : Supported s k :=
  fun _ _ d => d.trans h

private lemma from_pow {s k : ℕ} (h : s ∣ k) (n : ℕ) : Supported (s ^ n) k :=
  fun _ hp hd => (hp.dvd_of_dvd_pow hd).trans h

/-- A concrete failure at s. The remainder loses prime p and gains prime q. -/
def Witness (k s p q : ℕ) : Prop :=
  0 < s ∧ k ≤ s ∧ Supported s k ∧ Nat.Prime p ∧ p ∣ k ∧ ¬ p ∣ s % k ∧
  Nat.Prime q ∧ q ∣ s % k ∧ ¬ q ∣ k

theorem Witness.refutes {k s p q : ℕ} (w : Witness k s p q) : ¬ residueProperty k := by
  obtain ⟨hs,_,hu,hp,hd,hmiss,hq,hq',hbad⟩ := w
  intro h
  exact hbad (h s hs hu (fun f => hmiss (f p hp hd)) q hq hq')

private theorem factors10 : (10 : ℕ).primeFactors.card = 2 := by
  rw [show (10:ℕ) = 2*5 by decide,Nat.primeFactors_mul (by decide) (by decide),
    Nat.prime_two.primeFactors,(show Nat.Prime 5 by decide).primeFactors]
  decide

/-- The converse fails even on the non-prime-powers in the domain. -/
theorem counterexample10 :
    (10:ℕ).primeFactors.card = 2 ∧ ¬ IsPrimePow (10:ℕ) ∧ 16 % 10 = 6 ∧
    Witness 10 16 5 3 ∧ ¬ residueProperty 10 := by
  have w : Witness 10 16 5 3 :=
    ⟨by decide,by decide,from_pow (s := 2) (by decide) 4,by decide,by decide,
      by decide,by decide,by decide,by decide⟩
  exact ⟨factors10,by rw [isPrimePow_iff_card_primeFactors_eq_one,factors10]; decide,
    rfl,w,w.refutes⟩

theorem example30 : 81 % 30 = 21 ∧ Witness 30 81 2 7 ∧ ¬ residueProperty 30 := by
  have w : Witness 30 81 2 7 :=
    ⟨by decide,by decide,from_pow (s := 3) (by decide) 4,by decide,by decide,
      by decide,by decide,by decide,by decide⟩
  exact ⟨rfl,w,w.refutes⟩

/-- The obstruction at modulus 10 from t = 27 lifts to modulus 60
using the complementary factor 6. -/
theorem example60 :
    Supported 27 60 ∧ Nat.Coprime 27 10 ∧ 27 % 10 = 7 ∧
    6 * 27 % 60 = 42 ∧ Witness 60 162 5 7 ∧ ¬ residueProperty 60 := by
  have h27 : Supported 27 60 := from_pow (s := 3) (by decide) 3
  have h162 : Supported (6 * 27) 60 := by
    intro p hp hd
    exact (hp.dvd_mul.mp hd).elim (fun d => d.trans (by decide)) (h27 p hp)
  have w : Witness 60 162 5 7 :=
    ⟨by decide,by decide,h162,by decide,by decide,by decide,by decide,by decide,by decide⟩
  exact ⟨h27,by decide,rfl,rfl,w,w.refutes⟩

/-- The positive example holds for every supported test integer. -/
theorem example6 : ¬ IsPrimePow (6:ℕ) ∧ residueProperty 6 := by
  constructor
  · rw [isPrimePow_iff_card_primeFactors_eq_one,show (6:ℕ) = 2*3 by decide,
      Nat.primeFactors_mul (by decide) (by decide),Nat.prime_two.primeFactors,
      Nat.prime_three.primeFactors]
    decide
  intro s _ hs hm
  have nz : s % 6 ≠ 0 := by
    intro eq
    exact hm (fun p _ _ => by rw [eq]; exact dvd_zero _)
  have n5 : s % 6 ≠ 5 := by
    intro eq
    obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd (show s ≠ 1 by omega)
    have dp := hs p hp d
    have d5 : p ∣ 5 := by rw [← eq]; exact (Nat.dvd_mod_iff dp).mpr d
    exact (by decide : ¬ 5 ∣ 6) (((Nat.prime_dvd_prime_iff_eq hp
      (show Nat.Prime 5 by decide)).mp d5) ▸ dp)
  rcases show s % 6 = 1 ∨ s % 6 = 2 ∨ s % 6 = 3 ∨ s % 6 = 4 by omega with e|e|e|e
  · rw [e]; exact from_dvd (by decide)
  · rw [e]; exact from_dvd (by decide)
  · rw [e]; exact from_dvd (by decide)
  · rw [e]; exact from_pow (s := 2) (by decide) 2

end A396967

namespace OpenMath.Triangle

/-- Bits at vertices 0, 1 and 2, respectively. -/
def rule001 : Rule := fun i => i == 2

/-- The leading digit of the code is the active vertex, followed
by the values in vertex order. Leading zeros are suppressed. -/
def decode4 (u : ℕ) : State 4 :=
  (⟨u / 1000 % 3,Nat.mod_lt _ (by decide)⟩, fun i => ↑(u / 10 ^ (2 - i.val) % 10))

def run4Table : List ℕ := [
  111,1121,321,1311,2312,112,1122,322,1312,2313,1303,
  303,1333,2332,132,1102,102,1112,2113,1103,103,
  1113,2110,110,1120,320,1310,2311,1321,121,
  1131,2130,130,1100,100,1110,2111,1121]

def sample4 (t : ℕ) : State 4 := decode4 (run4Table.getD t 0)

private theorem update4 : ∀ t : Fin 37, step rule001 (sample4 t.val) = sample4 (t.val+1) := by
  decide

theorem example4_table (t : ℕ) (ht : t ≤ 37) : run 4 rule001 0 t = sample4 t := by
  induction t with
  | zero => rw [run_zero]; decide
  | succ t ih =>
    rw [run_succ,ih (by omega)]
    exact update4 ⟨t,ht⟩

/-- Time 10 is the first hit, while the unrestricted states at times
35, 36 and 37 exhibit the all-ones return with a different active vertex. -/
theorem example4 :
    hit 4 rule001 0 10 ∧ (∀ t, 1 ≤ t → t < 10 → ¬ hit 4 rule001 0 t) ∧
    run 4 rule001 0 35 = decode4 1110 ∧ run 4 rule001 0 36 = (2, fun _ => 1) ∧
    run 4 rule001 0 37 = run 4 rule001 0 1 := by
  unfold hit
  rw [example4_table 10 (by decide),example4_table 35 (by decide),
    example4_table 36 (by decide),example4_table 37 (by decide),
    example4_table 1 (by decide)]
  refine ⟨by decide,?_,by decide,by decide,by decide⟩
  intro t _ h
  rw [example4_table t (by omega)]
  have checked : ∀ t : Fin 10, (sample4 t.val).2 (sample4 t.val).1 ≠ 0 := by decide
  exact checked ⟨t,h⟩

/-- The most significant of the three bits goes to vertex 0. -/
def readBits (u : Fin 8) : Rule := fun i => (u.val / 2 ^ (2 - i.val)) % 2 == 1

/-- Encode successive receivers by concatenating their decimal digits.
The length is fixed, so leading zeros are implicit. -/
def receivers (r : Rule) : ℕ → ℕ
  | 0 => 0
  | t+1 => 10 * receivers r t + (run 2 r 0 (t+1)).1.val

/-- The displayed receiver lists, ordered by the eight bit strings. -/
theorem receiver_table : ∀ u : Fin 8,
    receivers (readBits u) 9 = ([101212020,101201012,120201020,121021210,
      212012120,202102021,210102010,202121010] : List ℕ).getD u.val 0 := by
  decide

/-- The parity states in the final columns of the table. -/
theorem receiver_parity : ∀ r : Rule, run 2 r 0 1 =
    if r 0 then (2, fun i => if i = 2 then 0 else 1)
    else (1, fun i => if i = 1 then 0 else 1) := by
  decide

theorem modulus2 : ∀ r : Rule, ∀ i : Node, hit 2 r i 1 := by
  unfold hit
  decide

end OpenMath.Triangle
