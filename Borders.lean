import PlanarCounts

/-!
# Faces bordering the exterior of the circle union

A common point alone is insufficient: a face must share a whole edge
with the exterior. The exterior is the strict outside of every disk.
-/
namespace A401663.Plane
open Set Real
noncomputable section
variable {n : ℕ}

/-- Sharing a side with the exterior of all the closed disks. -/
def Borders (n : ℕ) (F : Set X) : Prop :=
  ∃ E ∈ pieces n F, E ⊆ frontier (chamber (∅ : Set (Fin n)))

theorem borders_iff (hn : 2 ≤ n) {i j : Fin n} (h : w i j < π) :
    Borders n (chamber (block i j)) ↔ i = j := by
  constructor
  · rintro ⟨E,⟨x,⟨k,hx⟩,rfl⟩,he⟩
    have ex : x ∈ arc (chamber (∅ : Set (Fin n))) k :=
      ⟨he (mem_connectedComponentIn ⟨k,hx⟩), hx.2⟩
    rw [arc_eq_cut hn] at hx ex
    have only : ∀ t ∈ block i j, t = k := by
      intro t ht
      by_contra ne
      exact ((hx.2 t ne).1 ht).asymm ((ex.2 t ne).2 (notMem_empty _))
    have hi : i ∈ block i j := by
      change w i i ≤ w i j
      rw [diag]
      exact (spec i j).2.1
    exact (only i hi).trans (only j (le_refl (w i j))).symm
  · rintro rfl
    have eq : block i i = {i} := by
      ext k
      change w i k ≤ w i i ↔ k = i
      refine ⟨fun hk => row i (le_antisymm hk ?_),by rintro rfl; exact le_rfl⟩
      rw [diag]; exact (spec i k).2.1
    have hf : flipAt (block i i) i = ∅ := by
      rw [eq]
      ext k
      by_cases e : k = i <;> simp [flipAt,e]
    have ha := (arc_iff_flip hn (chamber_block_nonempty hn h) i).mpr (.inl hf)
    obtain ⟨x,hx⟩ := ha
    refine ⟨_,⟨x,⟨i,hx⟩,rfl⟩,?_⟩
    intro y hy
    have a := regular_component_subset hx hy
    have b : y ∈ arc (chamber (∅ : Set (Fin n))) i := by
      rw [arc_eq_cut hn] at a ⊢
      refine ⟨a.1,fun k hk => ⟨fun he => he.elim,fun _ => ?_⟩⟩
      exact (a.2 k hk).2 (by simpa only [eq,mem_singleton_iff] using hk)
    exact b.1

theorem border_triangle (hn : 5 ≤ n) {F : Set X} (hf : IsFace n F)
    (hb : Borders n F) : sideNumber n F = 3 := by
  have hn' : 2 ≤ n := by omega
  obtain ⟨i,j,h,rfl⟩ := block_for_face hn' hf
  obtain rfl := (borders_iff hn' h).mp hb
  have hl : SideCount.leftExt w i i := by
    unfold SideCount.leftExt
    rw [diag]; exact cp hn i
  have hr : SideCount.rightExt w i i := by
    unfold SideCount.rightExt
    rw [diag]; exact rp hn i
  rw [sides_block hn' i i h]
  simp [SideCount.sides,hl,hr]

end
end A401663.Plane
