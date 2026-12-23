import SharpBits

/-! The loops in the finite checker, interpreted as statements about rows. -/
namespace A381700.Sharp

theorem cast_back (x : UInt32) : x.toNat.toUInt32 = x := UInt32.ofNat_toNat

def Early (a : Row) (d : ℕ) : Prop :=
  ∃ k, Key k ∧ Good k ∧ (advance (slot a k) d.toUInt32 k.toUInt32).toNat % 1024 = 1023

def Prepared (a : Row) (d : ℕ) (s : Row) (i : ℕ) : Prop :=
  s.size = 2331-i ∧ ∀ k, Key k → i < k →
    slot s k = advance (slot a k) d.toUInt32 k.toUInt32

def Next (a b : Row) (d : ℕ) : Prop := Prepared a d b 0

theorem extend_prepared {a s : Row} {d : ℕ} {i : UInt32} (hi : Key i.toNat)
    (hs : Prepared a d s i.toNat) :
    Prepared a d (s.push (advance (slot a i.toNat) d.toUInt32 i)) (i-1).toNat := by
  obtain ⟨he,h⟩ := hs
  obtain ⟨hp,hb⟩ := hi
  rw [pred_value hp]
  constructor
  · rw [Array.size_push,he]; omega
  intro k hk hlt
  have hk' := hk.2
  unfold slot
  rw [getElem!_pos _ _ (by rw [Array.size_push,he]; omega), Array.getElem_push]
  split
  · rename_i hl
    have hh := h k hk (by omega)
    unfold slot at hh
    rw [getElem!_pos s (2331-k) hl] at hh
    exact hh
  · have : k = i.toNat := by omega
    subst k
    rw [cast_back]

theorem fill_sound {a : Row} {d : ℕ} (he : ¬Early a d) (i : UInt32)
    (hi : i.toNat ≤ 2331) (s : Row) (hs : Prepared a d s i.toNat) :
    Next a (fill a d.toUInt32 i s) d := by
  rw [fill]
  split
  · rename_i hz
    rw [hz] at hs
    exact hs
  · rename_i hn
    have hp : 0 < i.toNat := by omega
    rw [offset hi]
    dsimp only
    split
    · rename_i hg
      obtain ⟨hfull,hgood⟩ := Bool.and_eq_true_iff.mp hg
      exfalso
      apply he
      refine ⟨i.toNat, ⟨hp,hi⟩, goodK_sound i hi hgood, ?_⟩
      rw [cast_back]
      have hx := congrArg UInt32.toNat (eq_of_beq hfull)
      rw [UInt32.toNat_mod] at hx
      exact hx
    · exact fill_sound he (i-1) (by rw [pred_value hp]; omega) _
        (extend_prepared ⟨hp,hi⟩ hs)
termination_by i.toNat
decreasing_by apply count_down; assumption

theorem step_sound {a : Row} {d : ℕ} (he : ¬Early a d) :
    Next a (step a d) d := by
  apply fill_sound he
  · rw [bound_value]
  · rw [bound_value]
    exact ⟨by simp, fun _ hk hlt => False.elim (Nat.not_lt.mpr hk.2 hlt)⟩

theorem next_arithmetic {a b : Row} {d k : ℕ} (va : Valid a) (hd : d < 10)
    (hn : Next a b d) (hk : Key k) :
    carry b k = column a d k / 10 ∧
    seen b k = seen a k ||| 2 ^ (column a d k % 10) := by
  have hx : k.toUInt32.toNat = k := cast_small (by have := hk.2; omega)
  have he := advance_correct (i := k.toUInt32) va hd (hx.symm ▸ hk)
  rw [hx] at he
  unfold carry seen
  rw [hn.2 k hk hk.1]
  exact he

theorem next_valid {a b : Row} {d : ℕ} (va : Valid a) (hd : d < 10)
    (hn : Next a b d) : Valid b := by
  refine ⟨hn.1, fun k hk => ?_⟩
  rw [(next_arithmetic va hd hn hk).1]
  have hh := column_bound va hd hk
  omega

theorem finish_sound {a : Row} {need : UInt32} (va : Valid a)
    (i : UInt32) (hi : i.toNat ≤ 2331) (hf : finish a need i = true) :
    ∃ k, Key k ∧ Good k ∧
      ((seen a k ||| (ordinary (carry a k)).toNat) &&& need.toNat) = need.toNat := by
  rw [finish] at hf
  split at hf
  · contradiction
  · rename_i hn
    have hp : 0 < i.toNat := by omega
    rw [offset hi] at hf
    dsimp only at hf
    split at hf
    · rename_i h
      obtain ⟨he,hg⟩ := Bool.and_eq_true_iff.mp h
      refine ⟨i.toNat, ⟨hp,hi⟩, goodK_sound i hi hg, ?_⟩
      have hm := congrArg UInt32.toNat (eq_of_beq he)
      rw [UInt32.toNat_and, UInt32.toNat_or, UInt32.toNat_mod, UInt32.toNat_div,
        show (1024 : UInt32).toNat = 1024 from rfl] at hm
      have hc := va.2 i.toNat ⟨hp,hi⟩
      unfold carry slot at hc
      rw [lookup _ (by omega)] at hm
      exact hm
    · exact finish_sound va (i-1) (by rw [pred_value hp]; omega) hf
termination_by i.toNat
decreasing_by apply count_down; assumption

theorem same_sound {a b : Row} (i : UInt32) (hi : i.toNat ≤ 2331)
    (he : sameCarry a b i = true) (k : ℕ) (hk : Key k) (hle : k ≤ i.toNat) :
    carry a k = carry b k := by
  rw [sameCarry] at he
  split at he
  · have hp := hk.1
    omega
  · rename_i hn
    have hp : 0 < i.toNat := by omega
    rw [offset hi] at he
    split at he
    · rename_i h
      by_cases eq : k = i.toNat
      · subst k
        have hq := congrArg UInt32.toNat (eq_of_beq h)
        rw [UInt32.toNat_div,UInt32.toNat_div] at hq
        exact hq
      exact same_sound (i-1) (by rw [pred_value hp]; omega) he k hk
        (by rw [pred_value hp]; omega)
    · contradiction
termination_by i.toNat
decreasing_by apply count_down; assumption

end A381700.Sharp
