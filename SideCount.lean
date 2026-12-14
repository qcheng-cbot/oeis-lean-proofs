import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Counting sides from short directed arcs

The input is a matrix of directed angular differences with no ties in
any row or column. We count blocks by maximality in their two directions.
-/

namespace SideCount
open scoped Classical
open Finset
noncomputable section

variable {n : ℕ} (w : Fin n → Fin n → ℝ)

def leftExt (i j : Fin n) : Prop := ∃ k, w i j < w k j ∧ w k j < Real.pi

def rightExt (i j : Fin n) : Prop := ∃ k, w i j < w i k ∧ w i k < Real.pi

def sides (i j : Fin n) : ℕ :=
  (if i = j then 1 else 2) + (if leftExt w i j then 1 else 0) +
    (if rightExt w i j then 1 else 0)

def T (k : ℕ) : ℕ :=
  (univ.filter (fun p : Fin n × Fin n => w p.1 p.2 < Real.pi ∧ sides w p.1 p.2 = k)).card

def maximal (j : Fin n) : Prop :=
  ∃ i, w i j < Real.pi ∧ ¬ leftExt w i j ∧ ¬ rightExt w i j

def D : ℕ := (univ.filter (maximal w)).card

private def hit (p : Prop) : ℕ := if p then 1 else 0

private lemma sum_hit (P : Fin n → Prop) (hu : ∀ i j, P i → P j → i = j) :
    ∑ i, hit (P i) = hit (∃ i, P i) := by
  by_cases h : ∃ i, P i
  · obtain ⟨i,hi⟩ := h
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · simp [hit,hi,show ∃ i, P i from ⟨_,hi⟩]
    · exact fun j _ hji => if_neg (fun hj => hji (hu j i hj hi))
  · push Not at h
    simp [hit,h]

private def isMax (f : Fin n → ℝ) (i : Fin n) : Prop :=
  f i < Real.pi ∧ ¬∃ j, f i < f j ∧ f j < Real.pi

private lemma uniq (f : Fin n → ℝ) (hi : Function.Injective f)
    (i j : Fin n) (a : isMax f i) (b : isMax f j) : i = j := by
  apply hi
  exact le_antisymm (le_of_not_gt fun h => b.2 ⟨i,h,a.1⟩)
    (le_of_not_gt fun h => a.2 ⟨j,h,b.1⟩)

private lemma one_max (f : Fin n → ℝ) (hi : Function.Injective f)
    (h : ∃ j, 0 < f j ∧ f j < Real.pi) : ∑ i, hit (isMax f i) = 1 := by
  rw [sum_hit _ (uniq f hi)]
  obtain ⟨j,_,hj⟩ := h
  obtain ⟨i,hii,hmax⟩ := exists_max_image (univ.filter (fun i => f i < Real.pi)) f
    ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  apply if_pos
  exact ⟨i,(mem_filter.mp hii).2,fun ⟨k,hk,hk'⟩ =>
    (hmax k (mem_filter.mpr ⟨mem_univ _,hk'⟩)).not_gt hk⟩

private def isLeft (i j : Fin n) := w i j < Real.pi ∧ ¬ leftExt w i j
private def isRight (i j : Fin n) := w i j < Real.pi ∧ ¬ rightExt w i j

private lemma left_sum (ci : ∀ j, Function.Injective (fun i => w i j))
    (cp : ∀ j, ∃ i, 0 < w i j ∧ w i j < Real.pi) :
    ∑ i, ∑ j, hit (isLeft w i j) = n := by
  rw [sum_comm]
  have h (j : Fin n) : ∑ i, hit (isLeft w i j) = 1 := one_max _ (ci j) (cp j)
  simp [h]

private lemma right_sum (ri : ∀ i, Function.Injective (w i))
    (rp : ∀ i, ∃ j, 0 < w i j ∧ w i j < Real.pi) :
    ∑ i, ∑ j, hit (isRight w i j) = n := by
  have h (i : Fin n) : ∑ j, hit (isRight w i j) = 1 := one_max _ (ri i) (rp i)
  simp [h]

private def cell (k : ℕ) (i j : Fin n) :=
  hit (w i j < Real.pi ∧ sides w i j = k)

private lemma total_cell (k : ℕ) : T w k = ∑ i, ∑ j, cell w k i j := by
  rw [T, card_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases z : w i j < Real.pi ∧ sides w i j = k <;> simp only [cell,hit,z,if_false]

private lemma total_diag : (∑ i : Fin n, ∑ j : Fin n, hit (i = j)) = n := by
  have h (i : Fin n) : ∑ j : Fin n, hit (i = j) = 1 := by
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · simp [hit]
    · exact fun j _ hji => if_neg (Ne.symm hji)
  simp [h]

variable
  (diag : ∀ i, w i i = 0)
  (opp : ∀ i j, i ≠ j → ((0 < w i j ∧ w i j < Real.pi ∧ Real.pi < w j i) ∨
    (0 < w j i ∧ w j i < Real.pi ∧ Real.pi < w i j)))
  (ri : ∀ i, Function.Injective (w i))
  (ci : ∀ j, Function.Injective (fun i => w i j))
  (rp : ∀ i, ∃ j, 0 < w i j ∧ w i j < Real.pi)
  (cp : ∀ j, ∃ i, 0 < w i j ∧ w i j < Real.pi)

include diag opp in
private lemma short_count :
    2 * (∑ i, ∑ j, hit (w i j < Real.pi)) = n * n + n := by
  have h (i j : Fin n) : hit (w i j < Real.pi) + hit (w j i < Real.pi) =
      1 + hit (i = j) := by
    by_cases he : i = j
    · subst j; simp [hit,diag,Real.pi_pos]
    · rcases opp i j he with ⟨_,a,b⟩|⟨_,a,b⟩ <;> simp [hit,he,a,b.not_gt]
  have ht := sum_congr (s₁ := (univ : Finset (Fin n))) rfl (fun i _ =>
    sum_congr (s₁ := (univ : Finset (Fin n))) rfl (fun j _ => h i j))
  simp only [sum_add_distrib, total_diag] at ht
  have hs : (∑ i, ∑ j, hit (w j i < Real.pi)) = ∑ i, ∑ j, hit (w i j < Real.pi) :=
    sum_comm
  rw [hs, ← two_mul] at ht
  simpa using ht

include diag rp cp in
private lemma cell_facts (i j : Fin n) :
    (w i j < Real.pi → sides w i j = 2 ∨ sides w i j = 3 ∨ sides w i j = 4) ∧
    cell w 2 i j + cell w 3 i j + cell w 4 i j = hit (w i j < Real.pi) ∧
    2 * cell w 2 i j + cell w 3 i j =
      hit (i = j) + hit (isLeft w i j) + hit (isRight w i j) ∧
    cell w 2 i j = hit (w i j < Real.pi ∧ ¬ leftExt w i j ∧ ¬ rightExt w i j) := by
  by_cases h : i = j
  · subst j
    have l : leftExt w i i := by unfold leftExt; rw [diag]; exact cp i
    have r : rightExt w i i := by unfold rightExt; rw [diag]; exact rp i
    simp [sides,cell,hit,isLeft,isRight,l,r,diag,Real.pi_pos]
  · by_cases l : leftExt w i j <;> by_cases r : rightExt w i j <;>
      by_cases q : w i j < Real.pi <;> simp [sides,cell,hit,isLeft,isRight,h,l,r,q]

include diag ci rp cp in
private lemma count_two : T w 2 = D w := by
  rw [total_cell, sum_comm, D, card_filter]
  refine sum_congr rfl fun j _ => ?_
  let P (i : Fin n) := w i j < Real.pi ∧ ¬ leftExt w i j ∧ ¬ rightExt w i j
  have hu : ∀ a b, P a → P b → a = b := by
    intro a b ha hb
    exact uniq _ (ci j) a b ⟨ha.1,ha.2.1⟩ ⟨hb.1,hb.2.1⟩
  have he : (∑ i, cell w 2 i j) = ∑ i, hit (P i) := by
    exact sum_congr rfl (fun i _ => (cell_facts w diag rp cp i j).2.2.2)
  rw [he, sum_hit P hu]
  by_cases h : maximal w j
  · exact (if_pos h).trans (if_pos h).symm
  · exact (if_neg h).trans (if_neg h).symm

include diag opp ri ci rp cp in
/-- The three side counts are determined by the number of simultaneously
maximal columns. Row and column injectivity ensure uniqueness of extrema. -/
theorem counts :
    (∀ i j, w i j < Real.pi → sides w i j = 2 ∨ sides w i j = 3 ∨ sides w i j = 4) ∧
    2*T w 3 + 4*T w 2 = 6*n ∧
    2*T w 4 + 5*n = n*n + 2*T w 2 ∧ T w 2 = D w := by
  have hf := cell_facts w diag rp cp
  have he := sum_congr (s₁ := (univ : Finset (Fin n))) rfl (fun i _ =>
    sum_congr (s₁ := (univ : Finset (Fin n))) rfl (fun j _ => (hf i j).2.1))
  simp only [sum_add_distrib, ← total_cell] at he
  have hh := sum_congr (s₁ := (univ : Finset (Fin n))) rfl (fun i _ =>
    sum_congr (s₁ := (univ : Finset (Fin n))) rfl (fun j _ => (hf i j).2.2.1))
  simp only [sum_add_distrib, ← mul_sum, ← total_cell, total_diag,
    left_sum w ci cp, right_sum w ri rp] at hh
  have hs := short_count w diag opp
  refine ⟨fun i j => (hf i j).1, ?_, ?_, count_two w diag ci rp cp⟩ <;> omega

end
end SideCount


/- When the ordered directions lie in a short interval, some rows and
columns have no extensions even at the diagonal. We treat n=2,3,4
directly by replacing angular comparisons with integer comparisons. -/
namespace SideCount
open scoped Classical
open Finset
noncomputable section

private def linearSides {n : ℕ} (i j : Fin n) : ℕ :=
  (if i = j then 1 else 2) + (if 0 < i.val then 1 else 0) +
    (if j.val + 1 < n then 1 else 0)

private def linearT (n k : ℕ) : ℕ :=
  (univ.filter (fun p : Fin n × Fin n => p.1 ≤ p.2 ∧ linearSides p.1 p.2 = k)).card

private lemma linear_facts (n : ℕ) (lo : 2 ≤ n) (hi : n ≤ 4) :
    (∀ i j : Fin n, i ≤ j →
      linearSides i j = 2 ∨ linearSides i j = 3 ∨ linearSides i j = 4) ∧
    2*linearT n 3 + 4*linearT n 2 = 6*n ∧
    2*linearT n 4 + 5*n = n*n + 2*linearT n 2 ∧ linearT n 2 = 3 := by
  rcases show n = 2 ∨ n = 3 ∨ n = 4 by omega with h|h|h <;> subst n <;> decide

/-- In the three small linear configurations the two extreme singleton
blocks and the entire interval are precisely the three digons. -/
theorem small {n : ℕ} (w : Fin n → Fin n → ℝ) (lo : 2 ≤ n) (hi : n ≤ 4)
    (hlin : ∀ i j, i ≤ j → w i j = (j.val : ℝ) - i.val)
    (opp : ∀ i j, i ≠ j → ((0 < w i j ∧ w i j < Real.pi ∧ Real.pi < w j i) ∨
      (0 < w j i ∧ w j i < Real.pi ∧ Real.pi < w i j))) :
    (∀ i j, w i j < Real.pi → sides w i j = 2 ∨ sides w i j = 3 ∨ sides w i j = 4) ∧
    2*T w 3 + 4*T w 2 = 6*n ∧
    2*T w 4 + 5*n = n*n + 2*T w 2 ∧ T w 2 = 3 := by
  have hshort (i j : Fin n) (h : i ≤ j) : w i j < Real.pi := by
    rw [hlin i j h]
    have hj : (j.val : ℝ) ≤ 3 := by exact_mod_cast (show j.val ≤ 3 by omega)
    exact lt_of_le_of_lt ((sub_le_self _ (Nat.cast_nonneg _)).trans hj) Real.pi_gt_three
  have hs (i j : Fin n) : w i j < Real.pi ↔ i ≤ j := by
    refine ⟨fun hij => ?_,hshort i j⟩
    by_contra h
    have hji : j < i := lt_of_not_ge h
    rcases opp i j hji.ne' with ⟨_,_,h'⟩ | ⟨_,_,h'⟩
    · exact (hshort j i hji.le).not_gt h'
    · exact hij.not_gt h'
  have he (i j : Fin n) (hij : i ≤ j) : sides w i j = linearSides i j := by
    have hl : leftExt w i j ↔ 0 < i.val := by
      constructor
      · rintro ⟨k,hk,h'⟩
        rw [hlin i j hij,hlin k j ((hs k j).mp h'),sub_lt_sub_iff_left] at hk
        have hki : k.val < i.val := by exact_mod_cast hk
        omega
      · intro hp
        let k : Fin n := ⟨0,by omega⟩
        have hkj : k ≤ j := Nat.zero_le _
        refine ⟨k,?_,hshort k j hkj⟩
        rw [hlin i j hij,hlin k j hkj,sub_lt_sub_iff_left]
        exact_mod_cast (show k.val < i.val from hp)
    have hr : rightExt w i j ↔ j.val+1 < n := by
      constructor
      · rintro ⟨k,hk,h'⟩
        rw [hlin i j hij,hlin i k ((hs i k).mp h'),sub_lt_sub_iff_right] at hk
        have hjk : j.val < k.val := by exact_mod_cast hk
        omega
      · intro hp
        let k : Fin n := ⟨j.val+1,hp⟩
        have hjk : j < k := Nat.lt_succ_self _
        have hik := hij.trans hjk.le
        refine ⟨k,?_,hshort i k hik⟩
        rw [hlin i j hij,hlin i k hik,sub_lt_sub_iff_right]
        exact_mod_cast (show j.val < k.val from hjk)
    simp [sides,linearSides,hl,hr]
  have ht (k : ℕ) : T w k = linearT n k := by
    unfold T linearT
    congr 1
    apply filter_congr
    rintro ⟨i,j⟩ _
    by_cases hij : i ≤ j
    · simp [hs, hij, he i j hij]
    · simp [hs, hij]
  obtain ⟨hb,hu,hv,hw⟩ := linear_facts n lo hi
  simp only [ht]
  refine ⟨fun i j hij => ?_,hu,hv,hw⟩
  have hij' := (hs i j).mp hij
  rw [he i j hij']
  exact hb i j hij'

end
end SideCount
