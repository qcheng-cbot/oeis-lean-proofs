import Flip

/-!
# Single-index neighbors of an angular block

For a short block, toggling one index can preserve feasibility only by
deleting an endpoint or adjoining the very next index at one end while
keeping the new width below π. Conversely each such toggle is feasible.
Deletion of a singleton leads to the empty (exterior) pattern and is
counted only once. This works for every size, including n = 2.
-/

namespace A401663
open Real Finset
open scoped Classical
noncomputable section
variable {n : ℕ}

namespace Neighbors

private def cut (f : Fin n → ℝ) (x : Fin n) : Set (Fin n) := {k | f k ≤ f x}

/-- The immediate successor of x in the f-order, if it is below π. -/
private def nextShort (f : Fin n → ℝ) (x k : Fin n) : Prop :=
  f x < f k ∧ f k < π ∧ ∀ y, f x < f y → f k ≤ f y

private theorem count_next (f : Fin n → ℝ) (hf : Function.Injective f) (x : Fin n) :
    (univ.filter (nextShort f x)).card =
      if ∃ k, f x < f k ∧ f k < π then 1 else 0 := by
  split
  · rename_i hex
    obtain ⟨j,hj,hπ⟩ := hex
    let U := univ.filter (fun k => f x < f k)
    obtain ⟨k,hk,hmin⟩ := exists_min_image U f
      ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
    have m (y) (hy : f x < f y) : f k ≤ f y :=
      hmin y (mem_filter.mpr ⟨mem_univ _,hy⟩)
    have lk : f x < f k := (mem_filter.mp hk).2
    apply card_eq_one.mpr
    refine ⟨k,?_⟩
    ext y
    rw [mem_filter,mem_singleton,and_iff_right (mem_univ _)]
    constructor
    · intro hy
      exact hf (le_antisymm (hy.2.2 k lk) (m y hy.1))
    · rintro rfl
      exact ⟨lk,lt_of_le_of_lt (m j hj) hπ,m⟩
  · rename_i h
    rw [card_eq_zero,filter_eq_empty_iff]
    exact fun k _ hk => h ⟨k,hk.1,hk.2.1⟩

/-- Deletion of the upper endpoint of a cut leaves the preceding cut, or
the empty set if this was a singleton. -/
private theorem del (f : Fin n → ℝ) (hf : Function.Injective f) (x : Fin n)
    (hπ : f x < π) (hc : ∀ y, f y < π → Feasible (cut f y)) :
    Feasible (flipAt (cut f x) x) := by
  have he : flipAt (cut f x) x = {k | f k < f x} := by
    ext k
    by_cases h : k = x
    · subst k
      simp [cut]
    rw [mem_flipAt_ne _ h]
    change f k ≤ f x ↔ f k < f x
    exact ⟨fun l => lt_of_le_of_ne l (fun e => h (hf e)),fun l => le_of_lt l⟩
  rw [he]
  let U := univ.filter (fun k => f k < f x)
  by_cases h : U.Nonempty
  · obtain ⟨y,hy,hm⟩ := exists_max_image U f h
    have lt : f y < f x := (mem_filter.mp hy).2
    have e : {k | f k < f x} = cut f y := by
      ext k
      exact ⟨fun l => hm k (mem_filter.mpr ⟨mem_univ _,l⟩),fun l => lt_of_le_of_lt l lt⟩
    rw [e]
    exact hc y (lt.trans hπ)
  · left
    exact Set.eq_empty_iff_forall_notMem.mpr (fun k l =>
      h ⟨k,mem_filter.mpr ⟨mem_univ _,l⟩⟩)

private theorem add_to_cut (f : Fin n → ℝ) (hf : Function.Injective f) (x k : Fin n)
    (h : nextShort f x k) (hc : ∀ y, f y < π → Feasible (cut f y)) :
    Feasible (flipAt (cut f x) k) := by
  have he : flipAt (cut f x) k = cut f k := by
    ext y
    by_cases e : y = k
    · subst y
      simp [cut,h.1.not_ge]
    rw [mem_flipAt_ne _ e]
    change f y ≤ f x ↔ f y ≤ f k
    refine ⟨fun l => l.trans h.1.le,fun l => ?_⟩
    by_contra! lt
    exact e (hf (le_antisymm l (h.2.2 y lt)))
  rw [he]
  exact hc k h.2.1

private theorem must_be_next (f : Fin n → ℝ) (x k : Fin n)
    (hx : f x < f k) (hπ : f k < π) (hs : cut f k ⊆ flipAt (cut f x) k) :
    nextShort f x k := by
  refine ⟨hx,hπ,fun y hy => ?_⟩
  by_contra! lt
  have ne : y ≠ k := fun e => lt.ne (congrArg f e)
  exact hy.not_ge ((mem_flipAt_ne _ ne).mp (hs lt.le))

/-- Two successive short angles have total angle below a full turn. -/
private theorem add_w {x y z : Fin n} (a : w x y < π) (b : w y z < π) :
    w x z = w x y + w y z := by
  obtain ⟨k,hk⟩ := (spec x y).1
  obtain ⟨l,hl⟩ := (spec y z).1
  exact eq_of_lift ⟨k+l,by push_cast; linarith⟩
    (add_nonneg (spec x y).2.1 (spec y z).2.1) (by linarith)

private theorem diff_row {a x y : Fin n} (h : w a x ≤ w a y) :
    w x y = w a y - w a x := by
  obtain ⟨k,hk⟩ := (spec a x).1
  obtain ⟨l,hl⟩ := (spec a y).1
  exact eq_of_lift ⟨l-k,by push_cast; linarith⟩
    (sub_nonneg.mpr h) (by linarith [(spec a y).2.2,(spec a x).2.1])

/-- Read a block as a cut in either order. -/
private theorem rev (x y : Fin n) : block x y = cut (fun z => w z y) x := by
  ext k
  change w x k ≤ w x y ↔ w k y ≤ w x y
  constructor
  · intro h
    rw [diff_row h]
    exact sub_le_self _ (spec x k).2.1
  · intro h
    obtain ⟨a,ha⟩ := (spec x y).1
    obtain ⟨b,hb⟩ := (spec k y).1
    have e : w x k = w x y - w k y := eq_of_lift ⟨a-b,by push_cast; linarith⟩
      (sub_nonneg.mpr h) (by linarith [(spec x y).2.2,(spec k y).2.1])
    rw [e]
    exact sub_le_self _ (spec k y).2.1

private theorem forward (i j : Fin n) (h : w i j < π) :
    Feasible (cut (w i) j) := Or.inr ⟨i,j,h,rfl⟩

private theorem reverse (j i : Fin n) (h : w i j < π) :
    Feasible (cut (fun z => w z j) i) := Or.inr ⟨i,j,h,(rev i j).symm⟩

private theorem first (i j : Fin n) : i ∈ block i j := by
  change w i i ≤ w i j
  rw [diag]
  exact (spec i j).2.1

private theorem last (i j : Fin n) : j ∈ block i j := le_refl (w i j)

/-- A short block containing two indices contains the short block
between them. -/
private theorem between {i j : Fin n} {S : Set (Fin n)}
    (h : Feasible S) (hi : i ∈ S) (hj : j ∈ S) (hij : w i j < π) :
    block i j ⊆ S := by
  rcases h with rfl|⟨a,b,hπ,rfl⟩
  · exact (Set.notMem_empty _ hi).elim
  intro z hz
  have ai : w a i < π := lt_of_le_of_lt hi hπ
  have iz : w i z ≤ w i j := hz
  change w a z ≤ w a b
  rw [add_w ai (lt_of_le_of_lt iz hij)]
  exact (add_le_add_left iz _).trans ((add_w ai hij).symm.le.trans hj)

/-- For an added point, the linear order in the larger short block
determines whether it lies to the left or to the right. -/
private theorem direction {i j k : Fin n} {S : Set (Fin n)}
    (h : Feasible S) (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S)
    (hij : w i j < π) (hout : k ∉ block i j) :
    (w i j < w k j ∧ w k j < π) ∨ (w i j < w i k ∧ w i k < π) := by
  rcases h with rfl|⟨a,b,hπ,rfl⟩
  · exact (Set.notMem_empty _ hi).elim
  have ai : w a i < π := lt_of_le_of_lt hi hπ
  have aj : w a j < π := lt_of_le_of_lt hj hπ
  have ak : w a k < π := lt_of_le_of_lt hk hπ
  rcases le_or_gt (w a i) (w a k) with le|lt
  · right
    refine ⟨lt_of_not_ge hout,?_⟩
    rw [diff_row le]
    linarith [(spec a i).2.1]
  · left
    have e := add_w ai hij
    rw [diff_row (show w a k ≤ w a j by linarith [(spec i j).2.1])]
    constructor <;> linarith [(spec a k).2.1]

private theorem flip_iff {i j : Fin n} (hij : w i j < π) (k : Fin n) :
    Feasible (flipAt (block i j) k) ↔
      ((k = i ∨ k = j) ∨ nextShort (fun z => w z j) i k) ∨ nextShort (w i) j k := by
  constructor
  · intro h
    by_cases hki : k = i
    · exact Or.inl (Or.inl (Or.inl hki))
    by_cases hkj : k = j
    · exact Or.inl (Or.inl (Or.inr hkj))
    have mi := (mem_flipAt_ne _ (Ne.symm hki)).mpr (first i j)
    have mj := (mem_flipAt_ne _ (Ne.symm hkj)).mpr (last i j)
    have out : k ∉ block i j := fun hk =>
      (mem_flipAt_self _ _).mp (between h mi mj hij hk) hk
    have mk := (mem_flipAt_self _ _).mpr out
    rcases direction h mi mj mk hij out with ⟨lt,hπ⟩|⟨lt,hπ⟩
    · left; right
      have hs := between h mk mj hπ
      rw [rev k j,rev i j] at hs
      exact must_be_next (fun z => w z j) i k lt hπ hs
    · exact Or.inr (must_be_next (w i) j k lt hπ (between h mi mk hπ))
  · rintro (((rfl|rfl)|hl)|hr)
    · rw [rev]
      exact del _ (col j) _ hij (reverse j)
    · exact del _ (row i) _ hij (forward i)
    · rw [rev]
      exact add_to_cut _ (col j) _ _ hl (reverse j)
    · exact add_to_cut _ (row i) _ _ hr (forward i)

/-- The three sets of possible flips are pairwise disjoint. In particular
an added index cannot adjoin both ends under the shortness constraint. -/
private theorem split_count {i j : Fin n} (hij : w i j < π) :
    (univ.filter (fun k => Feasible (flipAt (block i j) k))).card =
      ({i,j} : Finset (Fin n)).card +
      (univ.filter (nextShort (fun z => w z j) i)).card +
      (univ.filter (nextShort (w i) j)).card := by
  let E : Finset (Fin n) := {i,j}
  let L := univ.filter (nextShort (fun z => w z j) i)
  let R := univ.filter (nextShort (w i) j)
  have he : univ.filter (fun k => Feasible (flipAt (block i j) k)) = E ∪ L ∪ R := by
    ext k
    simp only [E,L,R,mem_union,mem_insert,mem_singleton,mem_filter,mem_univ,true_and]
    exact flip_iff hij k
  have dL : Disjoint E L := by
    apply disjoint_left.mpr
    intro x hx h
    have e : w i j < w x j := (mem_filter.mp h).2.1
    rcases mem_insert.mp hx with rfl|h'
    · exact (lt_irrefl _ e)
    · obtain rfl := mem_singleton.mp h'
      rw [diag] at e
      exact e.not_ge (spec i x).2.1
  have dR : Disjoint (E ∪ L) R := by
    apply disjoint_left.mpr
    intro x hx hr
    have e : w i j < w i x := (mem_filter.mp hr).2.1
    rcases mem_union.mp hx with he|hl
    · rcases mem_insert.mp he with rfl|h'
      · rw [diag] at e
        exact e.not_ge (spec x j).2.1
      · obtain rfl := mem_singleton.mp h'
        exact lt_irrefl _ e
    · have s := add_w (mem_filter.mp hr).2.2.1 (mem_filter.mp hl).2.2.1
      linarith [(spec x j).2.1]
  rw [he,card_union_of_disjoint dR,card_union_of_disjoint dL]

end Neighbors

open Neighbors in
/-- Count all feasible single changes of sign, including a change
to the empty pattern. -/
theorem neighbor_count {i j : Fin n} (h : w i j < π) :
    (Finset.univ.filter (fun k => Feasible (flipAt (block i j) k))).card =
      SideCount.sides w i j := by
  have e : ({i,j} : Finset (Fin n)).card = if i = j then 1 else 2 := by
    split
    · rename_i h'
      simp [h']
    · exact card_pair (by assumption)
  rw [split_count h,e,count_next _ (col j),count_next _ (row i)]
  unfold SideCount.sides SideCount.leftExt SideCount.rightExt
  split_ifs <;> rfl

end
end A401663
