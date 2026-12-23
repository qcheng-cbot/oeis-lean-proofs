import SharpSemantics
import SharpPattern

/-!
From the finite computation to arbitrary input length. No bound on the
length of the actual input or of the unread part is assumed.
-/
namespace A381700.Sharp

def Safe (a : Row) (p v : ℕ) : Prop := Works a v ∨ Matches p v

theorem safe_step {a b : Row} {d v p : ℕ} (va : Valid a) (hd : d < 10)
    (hn : Next a b d) (hu : 0 < d+10*v) :
    Safe a p (d+10*v) ↔ Safe b (nextPos p d) v :=
  or_congr (next_works va hd hn hu) (matches_step hd hu)

/-- The induction hypothesis at a cut. The old rows have emitted subsets
of the current product digits. A smaller unread part can be handled at
any earlier cut, including the current cut. -/
def Earlier (a : Row) (p : ℕ) (past : Trace) (u : ℕ) : Prop :=
  (∀ m, 0 < m → m < u → Safe a p m) ∧
  ∀ r ∈ past, Grows r.1 a ∧ ∀ m, 0 < m → m < u → Safe r.1 r.2 m

theorem earlier_step {a b : Row} {p : ℕ} {past : Trace} {d v : ℕ}
    (va : Valid a) (hd : d < 10) (hn : Next a b d)
    (old : Earlier a p past (d+10*v)) :
    Earlier b (nextPos p d) ((b,nextPos p d)::past) v := by
  have hsmall : ∀ m, 0 < m → m < v → Safe b (nextPos p d) m := by
    intro m hp hl
    exact (safe_step va hd hn (by omega : 0 < d+10*m)).mp
      (old.1 _ (by omega) (by omega))
  refine ⟨hsmall,?_⟩
  intro c hc
  rcases List.mem_cons.mp hc with rfl|hc
  · exact ⟨fun _ _ _ h => h, hsmall⟩
  · obtain ⟨hg,hw⟩ := old.2 c hc
    exact ⟨grows_trans hg (grows va hd hn),fun m hp hl => hw m hp (by omega)⟩

theorem safe_repeat {a : Row} {p v : ℕ} {past : Trace}
    (hr : repeated a p past = true)
    (hall : ∀ r ∈ past, Grows r.1 a ∧ Safe r.1 r.2 v) : Safe a p v := by
  obtain ⟨r,hr',h⟩ := List.any_eq_true.mp hr
  obtain ⟨h',hc⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hp,hin⟩ := Bool.and_eq_true_iff.mp h'
  obtain ⟨hg,hs⟩ := hall r hr'
  rw [eq_of_beq hp]
  exact Or.imp_left (transfer (eq_of_beq hin) hc hg) hs

/-- An accepted node with all its descendants certifies every positive
unread input whose units digit is d. -/
theorem visit_sound (fuel : ℕ) {a : Row} {p : ℕ} {past : Trace} {d v : ℕ}
    (va : Valid a) (hd : d < 10) (hu : 0 < d+10*v)
    (old : Earlier a p past (d+10*v)) (hc : visit fuel [] a p past d = true) :
    Safe a p (d+10*v) := by
  induction fuel generalizing a p past d v with
  | _ =>
    by_cases he : Early a d
    · exact .inl (early_works va hd hu he)
    have hn := step_sound he
    have vb := next_valid va hd hn
    have hb : (step a d).isEmpty = false := by
      apply Bool.eq_false_iff.mpr
      rw [Ne, Array.isEmpty_iff_size_eq_zero, vb.1]
      decide
    rw [visit] at hc
    simp only [hb, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
       beq_iff_eq] at hc
    apply (safe_step va hd hn hu).mpr
    by_cases hv : v = 0
    · subst v
      rcases hc.1 with (hz|heq)|hf
      · omega
      · exact .inr (heq.symm ▸ matches_end)
      · exact .inl (end_works vb hf)
    rcases hc.2 with hr | hc'
    · apply safe_repeat hr
      intro c hmem
      obtain ⟨hg, hw⟩ := old.2 c hmem
      exact ⟨grows_trans hg (grows va hd hn),hw _ (by omega) (by omega)⟩
    first
    | contradiction
    | rename_i f ih
      have hvisit := List.all_eq_true.mp hc' (v%10) (List.mem_range.mpr (by omega))
      have hv' : v%10+10*(v/10) = v := Nat.mod_add_div v 10
      have hprev := earlier_step va hd hn old
      rw [← hv'] at hprev ⊢
      exact ih vb (by omega) (by omega) hprev hvisit

/-- Join ten routed subcomputations. -/
theorem join_route (fuel : ℕ) (a : Row) (q : ℕ) (past : Trace) (d : ℕ) (p : List ℕ)
    (hc : ∀ e, e < 10 → visit fuel (p ++ [e]) a q past d = true) :
    visit fuel p a q past d = true := by
  induction fuel generalizing a q past d p with
  | zero =>
    have h := hc 0 (by decide)
    rw [visit] at h ⊢
    exact h
  | succ f ih =>
    rw [visit.eq_def]
    by_cases hz : (step a d).isEmpty = true
    · simp [hz]
    have hall := fun e he => hc e he
    simp only [visit.eq_def (f+1), hz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true] at hall ⊢
    refine ⟨(hall 0 (by decide)).1, ?_⟩
    by_cases hr : repeated (step a d) (nextPos q d) past = true
    · exact .inl hr
    right
    cases p with
    | nil =>
      apply List.all_eq_true.mpr
      intro e he
      exact (hall e (List.mem_range.mp he)).2.resolve_left hr
    | cons x xs =>
      apply ih
      intro e he
      exact (hall e he).2.resolve_left hr

def FiniteResult : Prop :=
  ∀ u, 0 < u → u < 10 → ∀ t, t < 10 → ∀ h, h < 10 → shard u t h = true

theorem root_visits (check : FiniteResult) (d : ℕ) (hp : 0 < d) (hd : d < 10) :
    visit 63 [] initial 0 [] d = true := by
  apply join_route
  intro t ht
  apply join_route
  intro h hh
  exact check d hp hd t ht h hh

theorem initial_slot (k : ℕ) (hk : Key k) : slot initial k = 0 := by
  have hp := hk.1
  unfold slot initial
  rw [getElem!_pos _ _ (by simp; omega),Array.getElem_replicate]

theorem initial_valid : Valid initial := by
  refine ⟨by simp [initial],?_⟩
  intro k hk
  unfold carry
  rw [initial_slot k hk]
  exact hk.1

theorem initial_appears (k n j : ℕ) (hk : Key k) :
    Appears initial k n j ↔ j ∈ Nat.digits 10 (k*n) := by
  simp [Appears,seen,carry,initial_slot k hk]

theorem works_iff (n : ℕ) : Works initial n ↔ ∃ k, k ≤ 2331 ∧ Eligible n k := by
  constructor
  · rintro ⟨k,hk,hg,h⟩
    refine ⟨k,hk.2,hk.1,hg,?_⟩
    intro j hj
    exact (initial_appears k n j hk).mp (h j
      ((initial_appears 1 n j key_one).mpr (by simpa using hj)))
  · rintro ⟨k,hl,hp,hg,h⟩
    have hk : Key k := ⟨hp,hl⟩
    refine ⟨k,hk,hg,?_⟩
    intro j hj
    rw [initial_appears 1 n j key_one,one_mul] at hj
    exact (initial_appears k n j hk).mpr (h hj)

theorem append_zero {n : ℕ} (hp : 0 < n) (hw : Works initial n) : Works initial (10*n) := by
  obtain ⟨k,hl,hk,hg,h⟩ := (works_iff n).mp hw
  apply (works_iff _).mpr
  refine ⟨k,hl,hk,hg,?_⟩
  rw [Nat.digits_base_mul (by decide) hp, show k*(10*n)=10*(k*n) by ring,
      Nat.digits_base_mul (by decide) (Nat.mul_pos hk hp)]
  exact List.cons_subset_cons 0 h

/-- A terminal zero removes the obstruction for the exceptional family.
The multiplier 333 then suffices. -/
theorem shifted_copy (t : ℕ) : Works initial (10*copies (t+1)) := by
  have h : Eligible (10*copies 1) 333 := by decide
  apply (works_iff _).mpr
  refine ⟨333, by decide, h.1, h.2.1, ?_⟩
  have sub := h.2.2
  have aux : ∀ i, Nat.digits 10 (333*(10*copies i)) =
      0 :: Nat.digits 10 (333*copies i) := by
    intro i
    rw [show 333*(10*copies i) = 10*(333*copies i) by ring,
      Nat.digits_base_mul (by decide) (Nat.mul_pos (by decide) (copies_pos i))]
  rw [aux, Nat.digits_base_mul (by decide) (copies_pos 1)] at sub
  rw [aux, Nat.digits_base_mul (by decide) (copies_pos (t+1))]
  intro j hj
  have same : j ∈ Nat.digits 10 (copies (t+1)) ↔ j ∈ Nat.digits 10 (copies 1) := by
    simpa using copies_set (k:=1) (by decide) (by decide) t j
  rw [List.mem_cons,same,← List.mem_cons] at hj
  rw [List.mem_cons,copies_set (k:=333) (by decide) (by decide) t j,← List.mem_cons]
  exact sub hj

theorem sound (check : FiniteResult) {n : ℕ} (hn : 0 < n) :
    (∃ k, k ≤ 2331 ∧ Eligible n k) ∨ ∃ t, n = copies (t+1) := by
  rw [← works_iff,← matches_start]
  change Safe initial 0 n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have he := Nat.mod_add_div n 10
    by_cases hz : n%10=0
    · rw [hz,zero_add] at he
      left
      have hs := ih (n/10) (by omega) (by omega)
      rcases hs with hw|hm
      · exact he ▸ append_zero (n:=n/10) (by omega) hw
      · obtain ⟨t,ht⟩ := (matches_start _).mp hm
        rw [ht] at he
        exact he ▸ shifted_copy t
    have old : Earlier initial 0 [] (n%10+10*(n/10)) :=
      ⟨fun m hm hlt => ih m (by omega) hm, by simp⟩
    have hh := visit_sound 63 initial_valid (by omega) (by omega) old
      (root_visits check _ (by omega) (by omega))
    rwa [he] at hh

end A381700.Sharp
