import SharpCheck
import A381700

/-! Correctness of the decimal masks and the machine arithmetic. -/
namespace A381700.Sharp

theorem one_bit (v : UInt32) (h : v.toNat < 10) :
    ((1 : UInt32) <<< v).toNat = 2 ^ v.toNat := by
  rw [UInt32.toNat_shiftLeft, Nat.mod_eq_of_lt (show v.toNat < 32 by omega),
      Nat.shiftLeft_eq, show (1:UInt32).toNat = 1 from rfl, one_mul]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))

theorem cast_small {x : ℕ} (hx : x < 2^32) : x.toUInt32.toNat = x := by
  change x % 2^32 = x
  exact Nat.mod_eq_of_lt hx

theorem has_ordinary (n j : ℕ) :
    (ordinary n).toNat.testBit j = true ↔ j ∈ Nat.digits 10 n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [ordinary]
    split
    · subst n; simp
    · rename_i hn
      have h : (n%10).toUInt32.toNat = n%10 := cast_small (by omega)
      rw [UInt32.toNat_or, Nat.testBit_or, one_bit _ (by omega), h, Nat.testBit_two_pow,
          Nat.digits_eq_cons_digits_div (by decide : 1<10) hn, List.mem_cons,
          Bool.or_eq_true, ih _ (by omega), decide_eq_true_eq]
      tauto
theorem lookup (k : ℕ) (hk : k ≤ 2331) : masks[k]! = ordinary k := by
  unfold masks
  rw [getElem!_pos _ _ (by simp; omega), Array.getElem_ofFn]

theorem goodK_sound (k : UInt32) (hk : k.toNat ≤ 2331) (hg : goodK k = true) :
    Good k.toNat := by
  rw [goodK, lookup _ hk, bne_iff_ne] at hg
  by_contra h
  apply hg
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_and, show (0:UInt32).toNat = 0 from rfl,
      show (1020:UInt32).toNat = 1020 from rfl]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.zero_testBit]
  by_cases hj : (ordinary k.toNat).toNat.testBit j = true
  · have hj' := (has_ordinary _ _).mp hj
    have hsmall : j ≤ 1 := Nat.le_of_not_gt (fun hj => h ⟨j,hj',hj⟩)
    have hj01 : j = 0 ∨ j = 1 := by omega
    rcases hj01 with rfl | rfl <;> rw [hj] <;> decide
  · simp [Bool.eq_false_iff.mpr hj]

/-- A row lists the multipliers in decreasing order. -/
def slot (a : Row) (k : ℕ) := a[2331-k]!
def carry (a : Row) (k : ℕ) := (slot a k).toNat / 1024
def seen (a : Row) (k : ℕ) := (slot a k).toNat % 1024
def Key (k : ℕ) := 0 < k ∧ k ≤ 2331
def Valid (a : Row) := a.size = 2331 ∧ ∀ k, Key k → carry a k < k

theorem bound_value : bound.toNat = 2331 := rfl

theorem offset {i : UInt32} (hi : i.toNat ≤ 2331) :
    (bound-i).toNat = 2331-i.toNat := by
  rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le,bound_value]; exact hi),
    bound_value]

theorem pred_value {i : UInt32} (hi : 0 < i.toNat) :
    (i-1).toNat = i.toNat - 1 := by
  have h1 : (1:UInt32).toNat = 1 := rfl
  rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le,h1]; exact hi),h1]

def column (a : Row) (d k : ℕ) := carry a k + k*d

theorem column_bound {a : Row} {d k : ℕ} (va : Valid a) (hd : d < 10) (hk : Key k) :
    column a d k < 10*k := by
  have h := va.2 k hk
  have h' := Nat.mul_le_mul_left k (show d ≤ 9 by omega)
  unfold column
  omega

theorem advance_correct {a : Row} {d : ℕ} {i : UInt32}
    (va : Valid a) (hd : d < 10) (hi : Key i.toNat) :
    let x := advance (slot a i.toNat) d.toUInt32 i
    x.toNat / 1024 = column a d i.toNat / 10 ∧
    x.toNat % 1024 = seen a i.toNat ||| (2 ^ (column a d i.toNat % 10)) := by
  have hc := column_bound va hd hi
  have hmax := hi.2
  have hmul := Nat.mul_le_mul_left i.toNat (show d ≤ 9 by omega)
  have ht : (slot a i.toNat / 1024 + i*d.toUInt32).toNat = column a d i.toNat := by
    rw [UInt32.toNat_add, UInt32.toNat_div, UInt32.toNat_mul,
      cast_small (show d < 2^32 by omega),
      show (1024:UInt32).toNat = 1024 from rfl,
      Nat.mod_eq_of_lt (show i.toNat * d < 2^32 by omega)]
    change column a d i.toNat % 2^32 = _
    exact Nat.mod_eq_of_lt (by omega)
  have hs : (seen a i.toNat ||| 2^(column a d i.toNat % 10)) < 2^10 :=
    Nat.or_lt_two_pow (Nat.mod_lt _ (by decide)) (Nat.pow_lt_pow_right (by decide) (by omega))
  change _ < 1024 at hs
  dsimp only [advance]
  have h10 : (10:UInt32).toNat = 10 := rfl
  have h1024 : (1024:UInt32).toNat = 1024 := rfl
  rw [UInt32.toNat_add, UInt32.toNat_mul, UInt32.toNat_div, ht, h10, h1024,
      UInt32.toNat_or, UInt32.toNat_mod, h1024, one_bit _ (by rw [UInt32.toNat_mod, h10]; omega),
      UInt32.toNat_mod, ht, h10]
  unfold seen at *
  omega

end A381700.Sharp
