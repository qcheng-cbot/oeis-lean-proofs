import SharpRow

/-!
Semantics at an arbitrary cut in the decimal expansion.

For a positive unread part v, the remaining digits of product k are
precisely the ordinary decimal digits of k*v + carry. When v is zero
the carry contributes its ordinary digits alone. We never pad the carry.
-/
namespace A381700.Sharp

def Appears (a : Row) (k v j : ℕ) : Prop :=
  (seen a k).testBit j = true ∨ j ∈ Nat.digits 10 (k*v + carry a k)

def Works (a : Row) (v : ℕ) : Prop :=
  ∃ k, Key k ∧ Good k ∧ ∀ j, Appears a 1 v j → Appears a k v j

def Grows (a b : Row) : Prop :=
  ∀ k, Key k → ∀ j, (seen a k).testBit j = true → (seen b k).testBit j = true

theorem key_one : Key 1 := by unfold Key; omega
theorem input_zero {a : Row} (va : Valid a) : carry a 1 = 0 :=
  Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (va.2 1 key_one))

theorem input_lt {a : Row} (va : Valid a) : (slot a 1).toNat < 1024 := by
  have h := input_zero va
  unfold carry at h
  omega

theorem appears_small {a : Row} {k v j : ℕ} (h : Appears a k v j) : j < 10 := by
  rcases h with h | h
  · by_contra! hlt
    have h1 : seen a k < 2^10 := Nat.mod_lt _ (by decide)
    have h2 := Nat.testBit_lt_two_pow (lt_of_lt_of_le h1 (Nat.pow_le_pow_right
      (by decide : 0 < 2) hlt))
    rw [h] at h2
    contradiction
  · exact Nat.digits_lt_base (by decide) h

theorem changes {a : Row} {d k v j : ℕ} (hk : Key k) (hu : 0 < d + 10*v) :
    Appears a k (d+10*v) j ↔
      (seen a k ||| 2^(column a d k % 10)).testBit j = true ∨
        j ∈ Nat.digits 10 (k*v + column a d k / 10) := by
  have hp : 0 < k*(d+10*v) + carry a k :=
    Nat.add_pos_left (Nat.mul_pos hk.1 hu) _
  have he : k*(d+10*v) + carry a k =
      column a d k % 10 + 10*(k*v+column a d k / 10) := by
    have hm := Nat.div_add_mod (column a d k) 10
    rw [Nat.mul_add, show k*(10*v) = 10*(k*v) by ring, Nat.mul_add]
    unfold column at *
    omega
  unfold Appears
  rw [he] at hp ⊢
  rw [Nat.digits_add 10 (by decide) _ _ (by omega) (by omega),
      List.mem_cons,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq]
  tauto

theorem early_works {a : Row} {d v : ℕ} (va : Valid a) (hd : d < 10)
    (hu : 0 < d+10*v) (he : Early a d) : Works a (d+10*v) := by
  obtain ⟨k,hk,hg,hf⟩ := he
  have hc : k.toUInt32.toNat = k := cast_small (by have := hk.2; omega)
  have hx := advance_correct (i:=k.toUInt32) va hd (hc.symm ▸ hk)
  rw [hc] at hx
  refine ⟨k,hk,hg,fun j hj => (changes hk hu).mpr (.inl ?_)⟩
  rw [← hx.2, hf, show (1023 : ℕ) = 2^10-1 from rfl, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true (appears_small hj)

theorem grows {a b : Row} {d : ℕ} (va : Valid a) (hd : d < 10)
    (hn : Next a b d) : Grows a b := by
  intro k hk j hj
  rw [(next_arithmetic va hd hn hk).2, Nat.testBit_or, hj]
  rfl

theorem grows_trans {a b c : Row} (h : Grows a b) (h' : Grows b c) : Grows a c :=
  fun k hk j hj => h' k hk j (h k hk j hj)

theorem next_works {a b : Row} {d v : ℕ} (va : Valid a) (hd : d < 10)
    (hn : Next a b d) (hu : 0 < d+10*v) : Works a (d+10*v) ↔ Works b v := by
  have e : ∀ k, Key k → ∀ j, Appears a k (d+10*v) j ↔ Appears b k v j := by
    intro k hk j
    rw [changes hk hu]
    unfold Appears
    rw [(next_arithmetic va hd hn hk).1,(next_arithmetic va hd hn hk).2]
  constructor
  · rintro ⟨k,hk,hg,h⟩
    exact ⟨k,hk,hg,fun j hj => (e k hk j).mp (h j ((e 1 key_one j).mpr hj))⟩
  · rintro ⟨k,hk,hg,h⟩
    exact ⟨k,hk,hg,fun j hj => (e k hk j).mpr (h j ((e 1 key_one j).mp hj))⟩

theorem end_works {a : Row} (va : Valid a) (hf : finish a a[2330]! bound = true) :
    Works a 0 := by
  obtain ⟨k,hk,hg,hh⟩ := finish_sound va bound bound_value.le hf
  change (_ &&& (slot a 1).toNat) = (slot a 1).toNat at hh
  refine ⟨k,hk,hg,?_⟩
  intro j hj
  have hp : (slot a 1).toNat.testBit j = true := by
    simpa [Appears, input_zero va,seen,Nat.mod_eq_of_lt (input_lt va)] using hj
  have hb := congrArg (fun x : ℕ => x.testBit j) hh
  dsimp only at hb
  rw [Nat.testBit_and,hp,Bool.and_true,Nat.testBit_or,Bool.or_eq_true,
    has_ordinary] at hb
  simpa [Appears] using hb

/-- Repeating the input set and the carries suffices. The product masks
need only grow, so no already emitted occurrence can be lost. -/
theorem transfer {a b : Row} {v : ℕ}
    (hin : a[2330]! = b[2330]!) (hc : sameCarry a b bound = true)
    (hgrow : Grows b a) (hw' : Works b v) : Works a v := by
  have hi : slot a 1 = slot b 1 := hin
  obtain ⟨k,hk,hg,hw⟩ := hw'
  refine ⟨k,hk,hg,fun j hj => ?_⟩
  unfold Appears seen carry at hj
  rw [hi] at hj
  rcases hw j hj with hbit|hd
  · exact .inl (hgrow k hk j hbit)
  · right
    rw [same_sound bound bound_value.le hc k hk (by rw [bound_value]; exact hk.2)]
    exact hd

end A381700.Sharp
