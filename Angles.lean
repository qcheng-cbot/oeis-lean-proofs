import A401663
import SideCount

/-!
# Directed angles and bounded-face counts for A401663

Realize the abstract side count on the actual center directions 0,...,n−1.
A maximal short block ending at i exists exactly when the next angular
event relative to i has odd parity.
-/

namespace A401663
open Real
open scoped Classical
noncomputable section
variable {n : ℕ}

def Lift (a b : Fin n) (x : ℝ) : Prop :=
  ∃ k : ℤ, x = (b.val : ℝ) - a.val + 2*k*π

lemma representative (a b : Fin n) :
    ∃ x, Lift a b x ∧ 0 ≤ x ∧ x < 2*π := by
  let y := (b.val : ℝ) - a.val
  let k := ⌊y/(2*π)⌋
  have h : 0 < 2*π := by positivity
  have le : (k : ℝ)*(2*π) ≤ y := (le_div_iff₀ h).mp (Int.floor_le _)
  have lt : y < ((k : ℝ)+1)*(2*π) := (div_lt_iff₀ h).mp (Int.lt_floor_add_one _)
  refine ⟨y - k*(2*π), ⟨-k, ?_⟩, by linarith, by linarith⟩
  dsimp [y]
  push_cast
  ring

def w (a b : Fin n) : ℝ := Classical.choose (representative a b)

lemma spec (a b : Fin n) : Lift a b (w a b) ∧ 0 ≤ w a b ∧ w a b < 2*π :=
  Classical.choose_spec (representative a b)

lemma eq_of_lift {a b : Fin n} {x : ℝ} (hx : Lift a b x) (h0 : 0 ≤ x)
    (hp : x < 2*π) : w a b = x := by
  obtain ⟨⟨l,hl⟩,hl0,hlp⟩ := spec a b
  obtain ⟨k,hk⟩ := hx
  rcases lt_trichotomy k l with e|e|e
  · have h : (k : ℝ)+1 ≤ l := by exact_mod_cast (show k+1 ≤ l by omega)
    linarith [mul_le_mul_of_nonneg_right h pi_pos.le]
  · rw [e] at hk
    exact hl.trans hk.symm
  · have h : (l : ℝ)+1 ≤ k := by exact_mod_cast (show l+1 ≤ k by omega)
    linarith [mul_le_mul_of_nonneg_right h pi_pos.le]

lemma diag (i : Fin n) : w i i = 0 :=
  eq_of_lift ⟨0,by simp⟩ le_rfl (by positivity)

private lemma nonperiodic (d k : ℤ) (h : (k : ℝ)*π = d) : d = 0 := by
  by_cases e : k = 0
  · rw [e,Int.cast_zero,zero_mul] at h
    exact_mod_cast h.symm
  exact ((irrational_pi.intCast_mul e).ne_int d h).elim

lemma row (i : Fin n) : Function.Injective (w i) := by
  intro a b h
  obtain ⟨k,hk⟩ := (spec i a).1
  obtain ⟨l,hl⟩ := (spec i b).1
  have := nonperiodic ((b.val : ℤ)-a.val) (2*(k-l)) (by push_cast; linarith)
  omega

lemma col (i : Fin n) : Function.Injective (fun a => w a i) := by
  intro a b h
  change w a i = w b i at h
  obtain ⟨k,hk⟩ := (spec a i).1
  obtain ⟨l,hl⟩ := (spec b i).1
  have := nonperiodic ((a.val : ℤ)-b.val) (2*(k-l)) (by push_cast; linarith)
  omega

lemma opp (a b : Fin n) (hab : a ≠ b) :
    (0 < w a b ∧ w a b < π ∧ π < w b a) ∨ (0 < w b a ∧ w b a < π ∧ π < w a b) := by
  obtain ⟨⟨k,hk⟩,h0,hp⟩ := spec a b
  have pos : 0 < w a b := h0.lt_of_ne (fun h => hab (row a ((diag a).trans h)))
  have rev : w b a = 2*π - w a b :=
    eq_of_lift ⟨1-k,by push_cast; linarith⟩ (by linarith) (by linarith)
  rcases lt_trichotomy (w a b) π with h|h|h
  · left
    exact ⟨pos,h,by linarith⟩
  · have := nonperiodic ((a.val : ℤ)-b.val) (2*k-1) (by push_cast; linarith)
    omega
  · right
    exact ⟨by linarith,by linarith,h⟩

lemma short_forward (i j : Fin n) (e : j.val = i.val+1) :
    0 < w i j ∧ w i j < π := by
  have h : w i j = 1 := eq_of_lift ⟨0,by rw [e]; push_cast; ring⟩
    (by norm_num) (by linarith [pi_gt_three])
  rw [h]
  constructor <;> linarith [pi_gt_three]

lemma short_back (i j : Fin n) (e : i.val = j.val+4) :
    0 < w i j ∧ w i j < π := by
  have h : w i j = 2*π-4 := eq_of_lift ⟨1,by rw [e]; push_cast; ring⟩
    (by linarith [pi_gt_three]) (by linarith)
  rw [h]
  constructor <;> linarith [pi_gt_three,pi_lt_four]

lemma rp (hn : 5 ≤ n) (i : Fin n) : ∃ j, 0 < w i j ∧ w i j < π := by
  by_cases h : i.val+1 < n
  · exact ⟨⟨i.val+1,h⟩,short_forward _ _ rfl⟩
  · exact ⟨⟨i.val-4,by omega⟩,short_back _ _ (by dsimp; omega)⟩

lemma cp (hn : 5 ≤ n) (i : Fin n) : ∃ j, 0 < w j i ∧ w j i < π := by
  by_cases h : 0 < i.val
  · exact ⟨⟨i.val-1,by omega⟩,short_forward _ _ (by dsimp; omega)⟩
  · exact ⟨⟨4,by omega⟩,short_back _ _ (by dsimp; omega)⟩

/-- An odd-shift event cannot precede the departure of the left endpoint
of a block which already extends as far as possible to the left. -/
private lemma odd_event {u i : Fin n}
    (hl : ¬ SideCount.leftExt w u i) {d k : ℤ} (ha : Ahead n i.val d k)
    (ho : k % 2 = 1) : π - w u i ≤ δ d k := by
  obtain ⟨hlow,hhigh,hpos⟩ := ha
  by_contra! h
  let a : Fin n := ⟨((i.val : ℤ)+d).toNat,by omega⟩
  have ea : (a.val : ℝ) = i.val + (d : ℝ) := by
    exact_mod_cast (show (a.val : ℤ) = i.val + d by dsimp [a]; omega)
  have hk : (2:ℝ)*((↑((1-k)/2 : ℤ)) : ℝ) = 1-(k:ℝ) := by
    exact_mod_cast (show (2:ℤ)*((1-k)/2) = 1-k by omega)
  have hz := (spec u i).2.1
  have he : w a i = π - δ d k := by
    apply eq_of_lift _ (by linarith) (by linarith [pi_pos])
    exact ⟨(1-k)/2, by rw [hk,ea]; unfold δ; ring⟩
  exact hl ⟨a,by linarith,by linarith⟩

theorem maximal_iff (i : Fin n) :
    SideCount.maximal w i ↔ ∃ d k, Next n i.val d k ∧ k%2 = 1 := by
  constructor
  · rintro ⟨u,hx,hl,hr⟩
    obtain ⟨k,hk⟩ := (spec u i).1
    have hd : δ ((u.val : ℤ)-i.val) (1-2*k) = π - w u i := by
      unfold δ
      push_cast
      linarith
    refine ⟨(u.val : ℤ)-i.val,1-2*k,⟨⟨by omega,by omega,by linarith⟩,?_⟩,by omega⟩
    intro d z ha
    rw [hd]
    by_cases ho : z%2 = 1
    · exact odd_event hl ha ho
    obtain ⟨hlow,hhigh,hpos⟩ := ha
    by_contra! h
    let a : Fin n := ⟨((i.val : ℤ)+d).toNat,by omega⟩
    have ea : (a.val : ℝ) = i.val + (d : ℝ) := by
      exact_mod_cast (show (a.val : ℤ) = i.val + d by dsimp [a]; omega)
    have hz : (2:ℝ)*((↑(z/2 : ℤ)) : ℝ) = (z:ℝ) := by
      exact_mod_cast (show (2:ℤ)*(z/2) = z by omega)
    have he : w u a = w u i + δ d z := by
      apply eq_of_lift _ (by linarith [(spec u i).2.1]) (by linarith [pi_pos])
      refine ⟨k+z/2,?_⟩
      rw [ea,Int.cast_add,mul_add,hz,hk]
      unfold δ
      ring
    exact hr ⟨a,by linarith,by linarith⟩
  · rintro ⟨d,k,nx,odd⟩
    let s := Finset.univ.filter (fun a : Fin n => w a i < π)
    have ne : s.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [diag]; exact pi_pos⟩⟩
    obtain ⟨u,hu,maxu⟩ := Finset.exists_max_image s (fun a => w a i) ne
    have hx := (Finset.mem_filter.mp hu).2
    have hl : ¬ SideCount.leftExt w u i := by
      rintro ⟨a,ha,hp⟩
      exact ha.not_ge (maxu a (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩))
    refine ⟨u,hx,hl,?_⟩
    rintro ⟨a,ha,hp⟩
    obtain ⟨l,el⟩ := (spec u i).1
    obtain ⟨m,em⟩ := (spec u a).1
    have e : δ ((a.val : ℤ)-i.val) (2*(m-l)) = w u a - w u i := by
      unfold δ
      push_cast
      linarith
    have bound := nx.2 ((a.val : ℤ)-i.val) (2*(m-l)) ⟨by omega,by omega,by linarith⟩
    have lower := odd_event hl nx.1 odd
    linarith

theorem count_eq (n : ℕ) : SideCount.D (@w n) = D n := by
  unfold D SideCount.D
  rw [Finset.card_filter,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  simp only [turn,maximal_iff]

def T (n k : ℕ) : ℕ := SideCount.T (@w n) k

theorem digons (hn : 5 ≤ n) : T n 2 = D n :=
  (SideCount.counts w diag opp row col (rp hn) (cp hn)).2.2.2.trans (count_eq n)


/-- All widths, the identities for the side counts and the initial values. -/
theorem regions (hn : 2 ≤ n) :
    (∀ i j : Fin n, w i j < π → SideCount.sides w i j = 2 ∨
      SideCount.sides w i j = 3 ∨ SideCount.sides w i j = 4) ∧
    2*T n 3 + 4*T n 2 = 6*n ∧ 2*T n 4 + 5*n = n*n + 2*T n 2 ∧
    T n 2 = if n ≤ 4 then 3 else D n := by
  by_cases h : n ≤ 4
  · rw [if_pos h]
    apply SideCount.small w hn h _ opp
    intro i j hij
    have hle : (i.val : ℝ) ≤ j.val := by exact_mod_cast (show i.val ≤ j.val from hij)
    have hj : (j.val : ℝ) ≤ 3 := by exact_mod_cast (show j.val ≤ 3 by omega)
    exact eq_of_lift ⟨0,by simp⟩ (by linarith) (by linarith [pi_gt_three,Nat.cast_nonneg (α := ℝ) i.val])
  · rw [if_neg h]
    have h5 : 5 ≤ n := by omega
    obtain ⟨a,b,c,_⟩ := SideCount.counts w diag opp row col (rp h5) (cp h5)
    exact ⟨a,b,c,digons h5⟩

theorem digon_formula {h l p q : ℕ} (hn : 5 ≤ n) (f : Frame n h l p q) :
    T n 2 = if p%2=0 then h else if q%2=0 then l else 2*n-h-l :=
  (digons hn).trans f.formula

lemma five : T 5 2 = 3 := by
  have f : Frame 5 4 3 1 1 := by
    constructor <;> norm_num <;> linarith [pi_gt_three,pi_lt_four]
  rw [digon_formula (by decide) f]
  decide

theorem digon_step (hn : 2 ≤ n) :
    T (n+1) 2 = T n 2 ∨ T (n+1) 2 = T n 2 + 2 := by
  by_cases e : n ≤ 4
  · have a := (regions hn).2.2.2
    rw [if_pos e] at a
    left
    rw [a]
    by_cases h : n = 4
    · subst n
      exact five
    · rw [(regions (show 2 ≤ n+1 by omega)).2.2.2,if_pos (by omega)]
  · rw [digons (by omega),digons (by omega)]
    exact step n (by omega)

theorem digon_odd (hn : 2 ≤ n) : T n 2 % 2 = 1 := by
  rw [(regions hn).2.2.2]
  split
  · decide
  · exact odd n (by omega)

theorem digon_plateau :
    T 332 2 = 331 ∧ (∀ m, 333 ≤ m → m ≤ 688 → T m 2 = 333) ∧ T 689 2 = 335 ∧
    688%44 ≠ 4 ∧ 689%44 ≠ 4 := by
  rw [digons (by decide),digons (by decide)]
  exact ⟨plateau_edges.1,fun m a b => (digons (by omega)).trans (plateau m a b),plateau_edges.2⟩

theorem digon_runs (L : ℕ) : ∃ t : ℕ, 5+L ≤ t ∧
    ∀ j ≤ L, T (t-j) 2 + 2*j = t ∧ T (t+j) 2 = t := by
  obtain ⟨t,ht,h⟩ := long_runs (L+5)
  refine ⟨t,by omega,?_⟩
  intro j hj
  rw [digons (by omega),digons (by omega)]
  exact h j (by omega)

end
end A401663
