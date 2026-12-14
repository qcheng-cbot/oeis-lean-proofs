import BlockDef

/-!
# Changing one disk membership

A point crossing a regular arc of a bounding circle switches a single sign.
-/
namespace A401663
variable {n : ℕ}

/-- Toggle membership of precisely one index. -/
def flipAt (S : Set (Fin n)) (k : Fin n) : Set (Fin n) :=
  {x | if x = k then x ∉ S else x ∈ S}

@[simp] theorem mem_flipAt_self (S : Set (Fin n)) (k : Fin n) :
    k ∈ flipAt S k ↔ k ∉ S := by simp [flipAt]

theorem mem_flipAt_ne {k x : Fin n} (S : Set (Fin n)) (h : x ≠ k) :
    x ∈ flipAt S k ↔ x ∈ S := by simp [flipAt, h]

end A401663
