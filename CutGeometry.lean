import ArcDef

/-!
# The geometry of a single change of sign

Fix all signs except that of circle i. In inverted coordinates these
strict inequalities cut out a convex set. Its intersection with the line
of circle i is convex as well. Thus an arc with these signs is connected,
and whenever the two chambers exist, there is an arc between them.
-/
namespace A401663.Plane
open Set
noncomputable section
variable {n : ℕ}

/-- In inverted coordinates, leave the inequality for i unspecified. -/
private def strip (S : Set (Fin n)) (i : Fin n) : Set X :=
  {x | ∀ j : Fin n, j ≠ i → (j ∈ S → 1 < L j x) ∧ (j ∉ S → L j x < 1)}

private theorem strip_convex (S : Set (Fin n)) (i : Fin n) :
    Convex ℝ (strip S i) := by
  intro x hx y hy a b ha hb hab j he
  rw [L_add]
  constructor
  · intro hj
    exact (convex_Ioi (𝕜 := ℝ) (1 : ℝ)) (x := L j x) ((hx j he).1 hj)
      (y := L j y) ((hy j he).1 hj) ha hb hab
  · intro hj
    exact (convex_Iio (𝕜 := ℝ) (1 : ℝ)) (x := L j x) ((hx j he).2 hj)
      (y := L j y) ((hy j he).2 hj) ha hb hab

private def cutLine (S : Set (Fin n)) (i : Fin n) : Set X :=
  {x | L i x = 1 ∧ x ∈ strip S i}

private theorem line_convex (S : Set (Fin n)) (i : Fin n) :
    Convex ℝ (cutLine S i) := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_,strip_convex S i hx.2 hy.2 ha hb hab⟩
  rw [L_add,hx.1,hy.1,mul_one,mul_one,hab]

variable {S : Set (Fin n)} {i : Fin n} {x : X}

private theorem line_ne_zero (hx : x ∈ cutLine S i) : x ≠ 0 := by
  rintro rfl
  exact zero_ne_one ((L_zero i).symm.trans hx.1)

private theorem inv_cut (hx : x ≠ 0) :
    invPt x ∈ cut S i ↔ x ∈ cutLine S i := by
  simp only [cut,cutLine,strip,mem_setOf_eq,inv_eq _ hx,inv_in _ hx,inv_out _ hx]

private theorem cut_image (hn : 2 ≤ n) (S : Set (Fin n)) (i : Fin n) :
    cut S i = invPt '' cutLine S i := by
  ext x
  constructor
  · intro hx
    have hne : x ≠ 0 := by
      rintro rfl
      obtain ⟨j,hji⟩ : ∃ j : Fin n, j ≠ i := by
        by_cases h : i.val = 0
        · exact ⟨⟨1,by omega⟩,by intro he; have := congrArg Fin.val he; simp [h] at this⟩
        · exact ⟨⟨0,by omega⟩,by intro he; have := congrArg Fin.val he; simp [Ne.symm h] at this⟩
      by_cases hj : j ∈ S
      · exact ((hx.2 j hji).1 hj).ne (d_zero j)
      · exact ((hx.2 j hji).2 hj).ne (d_zero j).symm
    exact ⟨invPt x,(inv_cut (inv_ne hne)).mp (by rwa [inv_inv]),inv_inv x⟩
  · rintro ⟨y,hy,rfl⟩
    exact (inv_cut (line_ne_zero hy)).mpr hy

/-- A nonempty cut is a single connected piece, even when the omitted
circle is the only one with an inside sign. -/
theorem cut_connected (hn : 2 ≤ n) (S : Set (Fin n)) (i : Fin n) :
    IsPreconnected (cut S i) := by
  rw [cut_image hn]
  exact (line_convex S i).isPreconnected.image invPt
    fun _ hx => (inv_cont (line_ne_zero hx)).continuousWithinAt

private theorem inv_strip {T : Set (Fin n)} (hx : x ∈ chamber T)
    (same : ∀ j, j ≠ i → (j ∈ S ↔ j ∈ T)) :
    invPt x ∈ strip S i ∧ invPt x ∈ halfChamber T := by
  have hne : x ≠ 0 := by
    rintro rfl
    exact chamber_subset T hx i (d_zero i)
  have ht : invPt x ∈ halfChamber T :=
    (inv_chamber (inv_ne hne)).mp (by rwa [inv_inv])
  refine ⟨fun j he => ?_,ht⟩
  rw [same j he]
  exact ht j

/-- Two realized patterns differing only at i have a common regular
boundary piece. In inverted coordinates use the intermediate value
theorem for the affine functional on the convex strip. -/
theorem cut_of_flip (hn : 2 ≤ n) {S : Set (Fin n)} {i : Fin n}
    (hs : (chamber S).Nonempty) (ht : (chamber (flipAt S i)).Nonempty) :
    (cut S i).Nonempty := by
  obtain ⟨x,hx⟩ := hs
  obtain ⟨y,hy⟩ := ht
  obtain ⟨sx,tx⟩ := inv_strip (S := S) (i := i) hx (fun _ _ => Iff.rfl)
  obtain ⟨sy,ty⟩ := inv_strip (S := S) (i := i) hy
    (fun _ hj => (mem_flipAt_ne S hj).symm)
  have hL : Continuous (L i) := by unfold L; fun_prop
  have h := (strip_convex S i).isPreconnected
  have hex : ∃ z ∈ strip S i, L i z = 1 := by
    by_cases hi : i ∈ S
    · exact h.intermediate_value sy sx hL.continuousOn
        ⟨((ty i).2 (by simpa using hi)).le,((tx i).1 hi).le⟩
    · exact h.intermediate_value sx sy hL.continuousOn
        ⟨((tx i).2 hi).le,((ty i).1 ((mem_flipAt_self S i).mpr hi)).le⟩
  obtain ⟨z,hz,ez⟩ := hex
  rw [cut_image hn]
  exact ⟨invPt z,z,⟨ez,hz⟩,rfl⟩

end
end A401663.Plane
