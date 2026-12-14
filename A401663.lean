import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# OEIS A401663: transitions of the angular sweep

This file starts with the events i + kπ (0 ≤ i < n, k integral).
It verifies the number-theoretic part of the paper. The geometric reduction
from planar faces to angular transitions is a separate written argument.
-/

namespace A401663

open Real
noncomputable section
open scoped Classical

/-- For the event at i, the event at i+d+kπ is δ(d,k) radians away. -/
def δ (d k : ℤ) : ℝ := d + k * π

def Ahead (n i : ℕ) (d k : ℤ) : Prop :=
  0 ≤ i + d ∧ i + d < n ∧ 0 < δ d k

def Next (n i : ℕ) (d k : ℤ) : Prop :=
  Ahead n i d k ∧ ∀ d' k', Ahead n i d' k' → δ d k ≤ δ d' k'

/-- A change of event type is equivalent to an odd half-turn shift. -/
def turn (n i : ℕ) : ℕ := if ∃ d k, Next n i d k ∧ k % 2 = 1 then 1 else 0

/-- Count transitions over one half-period. -/
def D (n : ℕ) : ℕ := ∑ i ∈ Finset.range n, turn n i

/-- Consecutive brackets p/h < 1/π < q/l with the scale of n. -/
structure Frame (n h l p q : ℕ) : Prop where
  hp : 0 < h
  lp : 0 < l
  hn : h ≤ n
  ln : l ≤ n
  nhl : n ≤ h + l
  det : h*q = l*p + 1
  low : p * π < h
  high : (l : ℝ) < q * π

variable {n h l p q i : ℕ}

namespace Frame

theorem extend (f : Frame n h l p q) (hn : n < h+l) : Frame (n+1) h l p q :=
  { f with hn := by have := f.hn; omega
           ln := by have := f.ln; omega
           nhl := hn }

theorem split (f : Frame n h l p q) (hn : n = h+l) :
    Frame (n+1) (h+l) l (p+q) q ∨ Frame (n+1) h (h+l) p (p+q) := by
  have hh := f.hp
  have hl := f.lp
  have hd := f.det
  have hne : (↑(p+q : ℕ) : ℝ) * π ≠ ↑(h+l : ℕ) := by
    apply Irrational.ne_nat
    apply irrational_pi.natCast_mul
    have hq : q ≠ 0 := by
      rintro rfl
      simp at hd
    omega
  rcases lt_or_gt_of_ne hne with hlt|hgt
  · left
    exact ⟨by omega,hl,by omega,by omega,by omega,by nlinarith,hlt,f.high⟩
  · right
    exact ⟨hh,by omega,by omega,by omega,by omega,by nlinarith,f.low,hgt⟩

theorem exists_frame (n : ℕ) (hn : 0 < n) : ∃ h l p q, Frame n h l p q := by
  induction n, hn using Nat.le_induction with
  | base =>
    exact ⟨1,1,0,1,by constructor <;> norm_num; linarith [Real.pi_gt_three]⟩
  | succ n h ih =>
    obtain ⟨h,l,p,q,f⟩ := ih
    rcases f.nhl.lt_or_eq with hlt|he
    · exact ⟨_,_,_,_,f.extend hlt⟩
    · rcases f.split he with g|g <;> exact ⟨_,_,_,_,g⟩

private lemma coords (f : Frame n h l p q) (d k : ℤ) :
    ∃ A B : ℤ, d = h*A-l*B ∧ k = q*B-p*A := by
  have hd : (h:ℤ)*q = l*(p:ℤ)+1 := by exact_mod_cast f.det
  refine ⟨q*d+l*k,p*d+h*k,?_,?_⟩
  · linear_combination -d * hd
  · linear_combination -k * hd

private lemma distance {d k A B : ℤ} (hd : d = h*A-l*B) (hk : k = q*B-p*A) :
    δ d k = A*((h:ℝ)-p*π) + B*(q*π-l) := by
  rw [δ,hd,hk]
  push_cast
  ring

private lemma bounds (f : Frame n h l p q) (hi : i < n)
    {d k A B : ℤ} (ha : Ahead n i d k) (hd : d = h*A-l*B) (hk : k = q*B-p*A) :
    0 ≤ A ∧ 0 ≤ B ∧ (i < l → 1 ≤ A) ∧ (n ≤ i+h → 1 ≤ B) := by
  have hh : (0:ℤ) < h := by exact_mod_cast f.hp
  have hl : (0:ℤ) < l := by exact_mod_cast f.lp
  have hp := sub_pos.mpr f.low
  have hq := sub_pos.mpr f.high
  have hn := f.nhl
  obtain ⟨h1,h2,h3⟩ := ha
  rw [distance hd hk] at h3
  have pos : 1 ≤ A ∨ 1 ≤ B := by
    by_contra! h
    have aa : (A:ℝ) ≤ 0 := by exact_mod_cast (show A ≤ 0 by omega)
    have bb : (B:ℝ) ≤ 0 := by exact_mod_cast (show B ≤ 0 by omega)
    exact (not_le.mpr h3) (add_nonpos (mul_nonpos_of_nonpos_of_nonneg aa hp.le)
      (mul_nonpos_of_nonpos_of_nonneg bb hq.le))
  have ha' : 0 ≤ A := by
    by_contra! he
    have ha' := mul_le_mul_of_nonneg_left (show A ≤ -1 by omega) hh.le
    have hb' := mul_le_mul_of_nonneg_left (show 1 ≤ B by omega) hl.le
    simp only [mul_one,mul_neg] at ha' hb'
    omega
  have hb' : 0 ≤ B := by
    by_contra! he
    have ha' := mul_le_mul_of_nonneg_left (show 1 ≤ A by omega) hh.le
    have hb' := mul_le_mul_of_nonneg_left (show B ≤ -1 by omega) hl.le
    simp only [mul_one,mul_neg] at ha' hb'
    omega
  refine ⟨ha',hb',?_,?_⟩
  · intro lt
    by_contra! he
    have eq : A = 0 := by omega
    have hb := mul_le_mul_of_nonneg_left (show 1 ≤ B by omega) hl.le
    rw [eq, mul_zero] at hd
    rw [mul_one] at hb
    omega
  · intro le
    by_contra! he
    have eq : B = 0 := by omega
    have ha := mul_le_mul_of_nonneg_left (show 1 ≤ A by omega) hh.le
    rw [eq, mul_zero] at hd
    rw [mul_one] at ha
    omega

private lemma turn_of_next {d k : ℤ} (m : Next n i d k) :
    turn n i = if k % 2 = 1 then 1 else 0 := by
  unfold turn
  suffices (∃ d' k', Next n i d' k' ∧ k' % 2 = 1) ↔ k % 2 = 1 by simp only [this]
  refine ⟨?_,fun e => ⟨d,k,m,e⟩⟩
  rintro ⟨e,t,r,odd⟩
  have eq := le_antisymm (m.2 _ _ r.1) (r.2 _ _ m.1)
  unfold δ at eq
  have kt : k = t := by
    by_contra ne
    apply (irrational_pi.intCast_mul (sub_ne_zero.mpr ne)).ne_int (e-d)
    push_cast
    linarith
  rwa [kt]

private lemma next_of_bounds (f : Frame n h l p q) (hi : i < n)
    {d k A B : ℤ} (hd : d = h*A-l*B) (hk : k = q*B-p*A)
    (h1 : 0 ≤ i + d) (h2 : i + d < n)
    (ha : A = if i < l then 1 else 0) (hb : B = if n ≤ i+h then 1 else 0) :
    Next n i d k := by
  have hp := sub_pos.mpr f.low
  have hq := sub_pos.mpr f.high
  refine ⟨⟨h1,h2,?_⟩,?_⟩
  · rw [distance hd hk,ha,hb]
    have := f.nhl
    split <;> split <;> norm_num <;> linarith
  · intro d' k' H
    obtain ⟨X,Y,hd',hk'⟩ := f.coords d' k'
    obtain ⟨hx,hy,hx',hy'⟩ := f.bounds hi H hd' hk'
    rw [distance hd hk,distance hd' hk']
    apply add_le_add
    · apply mul_le_mul_of_nonneg_right _ hp.le
      exact_mod_cast (show A ≤ X by rw [ha]; split <;> grind)
    · apply mul_le_mul_of_nonneg_right _ hq.le
      exact_mod_cast (show B ≤ Y by rw [hb]; split <;> grind)

/-- The actual next event after i is determined by three possible steps. -/
theorem next_event (f : Frame n h l p q) (hi : i < n) :
    if i+h < n then Next n i h (-(p:ℤ))
    else if l ≤ i then Next n i (-(l:ℤ)) q
    else Next n i (h-(l:ℤ)) (q-(p:ℤ)) := by
  have := f.nhl
  have := f.hn
  have := f.ln
  split
  · apply f.next_of_bounds hi (A:=1) (B:=0) <;> first | simp | omega
    all_goals omega
  split
  · apply f.next_of_bounds hi (A:=0) (B:=1) <;> simp
    all_goals omega
  · apply f.next_of_bounds hi (A:=1) (B:=1) <;> first | simp | omega
    all_goals omega

theorem turn_formula (f : Frame n h l p q) (hi : i < n) :
    turn n i = if i+h < n then p % 2
      else if l ≤ i then q % 2 else (p+q) % 2 := by
  have next := f.next_event hi
  split
  · rw [if_pos (by assumption)] at next
    rw [turn_of_next next]
    split <;> omega
  rw [if_neg (by assumption)] at next
  split
  · rw [if_pos (by assumption)] at next
    rw [turn_of_next next]
    split <;> omega
  · rw [if_neg (by assumption)] at next
    rw [turn_of_next next]
    split <;> omega

/-- The transition sum expressed in the three step multiplicities. -/
theorem weighted (f : Frame n h l p q) :
    D n = (n-h)*(p%2) + (h+l-n)*((p+q)%2) + (n-l)*(q%2) := by
  have hn := f.hn
  have ln := f.ln
  have nhl := f.nhl
  let x := n-h
  let y := h+l-n
  let z := n-l
  have e : x+y+z = n := by unfold x y z; omega
  have a : ∑ i ∈ Finset.range x, turn n i = x*(p%2) := by
    calc
      _ = ∑ _i ∈ Finset.range x, p%2 := by
        apply Finset.sum_congr rfl
        intro i hi
        have hi' : i < n-h := Finset.mem_range.mp hi
        rw [f.turn_formula (by omega),if_pos (by omega)]
      _ = _ := by simp
  have b : ∑ i ∈ Finset.range y, turn n (x+i) = y*((p+q)%2) := by
    calc
      _ = ∑ _i ∈ Finset.range y, (p+q)%2 := by
        apply Finset.sum_congr rfl
        intro i hi
        have hi' : i < h+l-n := Finset.mem_range.mp hi
        unfold x
        rw [f.turn_formula (by omega),if_neg (by omega),if_neg (by omega)]
      _ = _ := by simp
  have c : ∑ i ∈ Finset.range z, turn n (x+y+i) = z*(q%2) := by
    calc
      _ = ∑ _i ∈ Finset.range z, q%2 := by
        apply Finset.sum_congr rfl
        intro i hi
        have hi' : i < n-l := Finset.mem_range.mp hi
        unfold x y
        rw [f.turn_formula (by omega),if_neg (by omega),if_pos (by omega)]
      _ = _ := by simp
  unfold D
  conv => lhs; enter [1]; rw [← e]
  rw [Finset.sum_range_add,Finset.sum_range_add,a,b,c]

theorem formula (f : Frame n h l p q) :
    D n = if p%2=0 then h else if q%2=0 then l else 2*n-h-l := by
  have hn := f.hn
  have ln := f.ln
  have nhl := f.nhl
  have ne : ¬ (p%2=0 ∧ q%2=0) := by
    rintro ⟨hp,hq⟩
    have e := congrArg (fun x : ℕ => x%2) f.det
    simp only [Nat.add_mod (l*p) 1, Nat.mul_mod h q, Nat.mul_mod l p,hp,hq] at e
    omega
  rw [f.weighted]
  by_cases hp : p%2=0
  · rw [if_pos hp,hp, show q%2=1 by omega, show (p+q)%2=1 by omega]
    simp only [mul_zero,mul_one]; omega
  rw [if_neg hp]
  by_cases hq : q%2=0
  · rw [if_pos hq,hq, show p%2=1 by omega, show (p+q)%2=1 by omega]
    simp only [mul_zero,mul_one]; omega
  rw [if_neg hq,show p%2=1 by omega,show q%2=1 by omega,show (p+q)%2=0 by omega]
  simp only [mul_zero,mul_one]; omega

theorem tight (n : ℕ) (hn : 0 < n) :
    ∃ h l p q, Frame n h l p q ∧ n < h+l := by
  obtain ⟨h,l,p,q,f⟩ := exists_frame n hn
  rcases f.nhl.lt_or_eq with lt|eq
  · exact ⟨_,_,_,_,f,lt⟩
  have hh := f.hp
  have hl := f.lp
  rcases f.split eq with g|g
  · refine ⟨h+l,l,p+q,q,?_,by omega⟩
    exact {g with hn:=by omega,ln:=by omega,nhl:=by omega}
  · refine ⟨h,h+l,p,p+q,?_,by omega⟩
    exact {g with hn:=by omega,ln:=by omega,nhl:=by omega}

end Frame

theorem step (n : ℕ) (hn : 0 < n) :
    D (n+1) = D n ∨ D (n+1) = D n + 2 := by
  obtain ⟨h,l,p,q,f,hlt⟩ := Frame.tight n hn
  have hh := f.hn
  have hl := f.ln
  rw [f.formula,(f.extend hlt).formula]
  split
  · exact Or.inl rfl
  split
  · exact Or.inl rfl
  · omega

theorem odd (n : ℕ) (hn : 0 < n) : D n % 2 = 1 := by
  induction n, hn using Nat.le_induction with
  | base =>
    have f : Frame 1 1 1 0 1 := by constructor <;> norm_num; linarith [Real.pi_gt_three]
    rw [f.formula]; decide
  | succ n h ih => rcases step n h with u|u <;> omega

theorem plateau (n : ℕ) (hn : 333 ≤ n) (hm : n ≤ 688) : D n = 333 := by
  by_cases h : n ≤ 355
  · have f : Frame n 22 333 7 106 := by
      constructor <;> norm_num <;> first | omega | linarith [pi_gt_d6,pi_lt_d6]
    rw [f.formula]; norm_num
  · have f : Frame n 355 333 113 106 := by
      constructor <;> norm_num <;> first | omega | linarith [pi_gt_d20,pi_lt_d20]
    rw [f.formula]; norm_num

theorem plateau_edges : D 332 = 331 ∧ D 689 = 335 ∧ 688%44 ≠ 4 ∧ 689%44 ≠ 4 := by
  have a : Frame 332 22 311 7 99 := by
    constructor <;> norm_num <;> linarith [pi_gt_d6,pi_lt_d6]
  have b : Frame 689 355 688 113 219 := by
    constructor <;> norm_num <;> linarith [pi_gt_d20,pi_lt_d20]
  rw [a.formula,b.formula]
  decide

/-- A frame with odd p and q always ends at a scale of complete alternation. -/
theorem saturated (f : Frame n h l p q) (hp : p%2=1) (hq : q%2=1) :
    D (h+l) = h+l := by
  have g : Frame (h+l) h l p q := {f with hn:=by omega,ln:=by omega,nhl:=le_rfl}
  rw [g.formula,if_neg (by omega),if_neg (by omega)]
  omega

private lemma separation (B : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x y : ℕ, 0 < x → x ≤ B → y ≤ B → ε ≤ |(x:ℝ)-y*π| := by
  let s := (Finset.Icc 1 (B+1)) ×ˢ Finset.range (B+1)
  let F : ℕ × ℕ → ℝ := fun z => |(z.1:ℝ)-z.2*π|
  have ne : s.Nonempty := ⟨(1,0),by simp [s]⟩
  obtain ⟨⟨x,y⟩,hx,hm⟩ := Finset.exists_min_image s F ne
  have pos : 0 < F (x,y) := by
    apply abs_pos.mpr
    change (x:ℝ)-y*π ≠ 0
    by_cases hy : y=0
    · have h := (Finset.mem_Icc.mp (Finset.mem_product.mp hx).1).1
      have hx' : 0 < x := h
      simp only [hy,Nat.cast_zero,zero_mul,sub_zero]
      positivity
    exact sub_ne_zero.mpr ((irrational_pi.natCast_mul hy).ne_nat x).symm
  refine ⟨_,pos,?_⟩
  intro r t hr rb tb
  exact hm (r,t) (by simp [s]; omega)

/-- Both horizontal lengths of any frame eventually exceed every bound. -/
theorem large_frames (B : ℕ) :
    ∃ N, ∀ n h l p q, N ≤ n → Frame n h l p q → B < h ∧ B < l := by
  obtain ⟨ε,hε,sep⟩ := separation B
  obtain ⟨N,hN⟩ := exists_nat_gt (π/ε)
  have e : π < N*ε := (div_lt_iff₀ hε).mp hN
  refine ⟨B+N,?_⟩
  intro n h l p q hn f
  have hh := f.hp
  have hl := f.lp
  have he := f.nhl
  have h1 : p < h := by
    have hp : (p:ℝ) < h := by nlinarith [f.low,Real.pi_gt_three, (show (0:ℝ) ≤ p by positivity)]
    exact_mod_cast hp
  have h2 : q ≤ l := by
    by_contra! hq
    nlinarith [f.det]
  have hlow := sub_pos.mpr f.low
  have hhigh := sub_pos.mpr f.high
  have heq : (l:ℝ)*(h-p*π)+h*(q*π-l) = π := by
    have hd : (h:ℝ)*q = l*(p:ℝ)+1 := by exact_mod_cast f.det
    linear_combination π * hd
  constructor
  · by_contra! hb
    have hsep := sep h p hh hb (by omega)
    rw [abs_of_pos hlow] at hsep
    have hn' : (N:ℝ) ≤ l := by exact_mod_cast (show N ≤ l by omega)
    have hsmall := mul_le_mul hn' hsep hε.le (Nat.cast_nonneg l)
    linarith [mul_nonneg (Nat.cast_nonneg h) hhigh.le]
  · by_contra! lb
    have hsep := sep l q hl lb (by omega)
    rw [abs_sub_comm,abs_of_pos hhigh] at hsep
    have hn' : (N:ℝ) ≤ h := by exact_mod_cast (show N ≤ h by omega)
    have hsmall := mul_le_mul hn' hsep hε.le (Nat.cast_nonneg h)
    linarith [mul_nonneg (Nat.cast_nonneg l) hlow.le]


theorem unbounded (B M : ℕ) : ∃ n : ℕ, M ≤ n ∧ B < D n := by
  obtain ⟨N,hN⟩ := large_frames B
  obtain ⟨h,l,p,q,f,lt⟩ := Frame.tight (N+M+1) (by omega)
  obtain ⟨hh,hl⟩ := hN _ _ _ _ _ (by omega) f
  by_cases hp : p%2=0
  · exact ⟨N+M+1,by omega,by rw [f.formula,if_pos hp]; omega⟩
  by_cases hq : q%2=0
  · exact ⟨N+M+1,by omega,by rw [f.formula,if_neg hp,if_pos hq]; omega⟩
  exact ⟨h+l,by omega,by rw [saturated f (by omega) (by omega)]; omega⟩

private lemma rises (M : ℕ) : ∃ n : ℕ, M < n ∧ D n ≠ D (n+1) := by
  by_contra! h
  have eq (n : ℕ) (hn : M+1 ≤ n) : D n = D (M+1) := by
    induction n,hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => rw [← h n hn,ih]
  obtain ⟨n,hn,lt⟩ := unbounded (D (M+1)) (M+1)
  rw [eq n hn] at lt
  exact lt_irrefl _ lt

/-- Arbitrarily long consecutive runs of rises by two followed by constant values.
The common peak equals its own index. -/
theorem long_runs (B : ℕ) : ∃ t : ℕ, 2*B < t ∧
    ∀ j ≤ B, D (t-j) + 2*j = t ∧ D (t+j) = t := by
  obtain ⟨M,hM⟩ := large_frames B
  obtain ⟨n,hn,rise⟩ := rises M
  obtain ⟨h,l,p,q,f,lt⟩ := Frame.tight n (by omega)
  obtain ⟨hh,hl⟩ := hM _ _ _ _ _ (by omega) f
  rw [f.formula,(f.extend lt).formula] at rise
  have hp : p%2 ≠ 0 := by intro e; simp [e] at rise
  have hq : q%2 ≠ 0 := by intro e; simp [e] at rise
  have hpq : (p+q)%2 = 0 := by omega
  refine ⟨h+l,by omega,?_⟩
  intro j hj
  constructor
  · have g : Frame (h+l-j) h l p q := {f with hn:=by omega,ln:=by omega,nhl:=by omega}
    rw [g.formula,if_neg hp,if_neg hq]
    omega
  · have g : Frame (h+l) h l p q := {f with hn:=by omega,ln:=by omega,nhl:=by omega}
    rcases g.split rfl with w|w
    · have v : Frame (h+l+j) (h+l) l (p+q) q :=
        {w with hn:=by omega,ln:=by omega,nhl:=by omega}
      rw [v.formula,if_pos hpq]
    · have v : Frame (h+l+j) h (h+l) p (p+q) :=
        {w with hn:=by omega,ln:=by omega,nhl:=by omega}
      rw [v.formula,if_neg hp,if_pos hpq]

end
end A401663
