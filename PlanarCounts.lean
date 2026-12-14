import Neighbors
import Origin
import Edge

/-!
# OEIS A401663, from plane topology to the arithmetic formulas

The left sides below count bounded connected components of the actual
circle complement. The number of sides is the number of connected
components of the frontier with all intersection vertices removed.
Theorem `piece_iff_edge` also identifies them with full graph edges.
-/
namespace A401663.Plane
open Set Real
open scoped Classical
noncomputable section
variable {n : ℕ}

theorem arc_iff_flip (hn : 2 ≤ n) {S : Set (Fin n)}
    (hs : (chamber S).Nonempty) (i : Fin n) :
    (arc (chamber S) i).Nonempty ↔ Feasible (flipAt S i) := by
  rw [arc_eq_cut hn, feasible_iff hn]
  exact ⟨flip_of_cut hn, cut_of_flip hn hs⟩

theorem sides_block (hn : 2 ≤ n) (i j : Fin n) (h : w i j < π) :
    sideNumber n (chamber (block i j)) = SideCount.sides w i j := by
  have hp (k : Fin n) : IsPreconnected (arc (chamber (block i j)) k) := by
    rw [arc_eq_cut hn]
    exact cut_connected hn _ _
  rw [piece_count _ hp, ← neighbor_count h]
  exact congrArg Finset.card (Finset.filter_congr (fun k _ =>
    arc_iff_flip hn (chamber_block_nonempty hn h) k))

/-- Count of actual bounded complementary components with exactly k edges. -/
def count (n k : ℕ) : ℕ := Nat.card {F : Set X // IsFace n F ∧ sideNumber n F = k}

theorem count_eq_T (hn : 2 ≤ n) (k : ℕ) : count n k = T n k :=
  census hn _ (sides_block hn) k

theorem classification (hn : 2 ≤ n) {F : Set X} (hf : IsFace n F) :
    sideNumber n F = 2 ∨ sideNumber n F = 3 ∨ sideNumber n F = 4 := by
  obtain ⟨i,j,h,rfl⟩ := block_for_face hn hf
  rw [sides_block hn i j h]
  exact (regions hn).1 i j h

theorem touches_origin (hn : 2 ≤ n) {F : Set X} (hf : IsFace n F)
    (h₂ : sideNumber n F = 2) : 0 ∈ frontier F := by
  obtain ⟨i,j,h,rfl⟩ := block_for_face hn hf
  rw [sides_block hn i j h] at h₂
  exact digon_origin hn h h₂

/-- Identities in natural numbers, with no truncated subtraction. -/
theorem equations (hn : 2 ≤ n) :
    2 * count n 3 + 4 * count n 2 = 6*n ∧
    2 * count n 4 + 5*n = n*n + 2 * count n 2 ∧
    count n 2 = if n ≤ 4 then 3 else D n := by
  simp only [count_eq_T hn]
  exact (regions hn).2

theorem formula {h l p q : ℕ} (hn : 5 ≤ n) (f : Frame n h l p q) :
    count n 2 = if p%2=0 then h else if q%2=0 then l else 2*n-h-l :=
  (count_eq_T (by omega) _).trans (digon_formula hn f)

theorem odd (hn : 2 ≤ n) : count n 2 % 2 = 1 := by
  rw [count_eq_T hn]
  exact digon_odd hn

/-- Both transition types, including the changes in the other two columns. -/
theorem increments (hn : 2 ≤ n) :
    (count (n+1) 2 = count n 2 ∧ count (n+1) 3 = count n 3 + 3 ∧
      count (n+1) 4 + 2 = count n 4 + n) ∨
    (count (n+1) 2 = count n 2 + 2 ∧ count (n+1) 3 + 1 = count n 3 ∧
      count (n+1) 4 = count n 4 + n) := by
  have hn' : 2 ≤ n+1 := by omega
  obtain ⟨a,b,_⟩ := equations hn
  obtain ⟨c,d,_⟩ := equations hn'
  have h : count (n+1) 2 = count n 2 ∨ count (n+1) 2 = count n 2 + 2 := by
    rw [count_eq_T hn', count_eq_T hn]
    exact digon_step hn
  rw [show (n+1)*(n+1) = n*n + 2*n + 1 by ring] at d
  omega

theorem plateau_counterexample :
    count 332 2 = 331 ∧ (∀ m, 333 ≤ m → m ≤ 688 → count m 2 = 333) ∧
    count 689 2 = 335 ∧ 688%44 ≠ 4 ∧ 689%44 ≠ 4 := by
  obtain ⟨a,b,c,d,e⟩ := digon_plateau
  exact ⟨(count_eq_T (by decide) _).trans a,
    fun m hm hm' => (count_eq_T (by omega) _).trans (b m hm hm'),
    (count_eq_T (by decide) _).trans c,d,e⟩

theorem runs (L : ℕ) : ∃ t : ℕ, 5+L ≤ t ∧
    ∀ j ≤ L, count (t-j) 2 + 2*j = t ∧ count (t+j) 2 = t := by
  obtain ⟨t,ht,h⟩ := digon_runs L
  refine ⟨t,ht,fun j hj => ?_⟩
  rw [count_eq_T (n:=t-j) (by omega),count_eq_T (n:=t+j) (by omega)]
  exact h j hj
end
end A401663.Plane
