import Plane
import Flip

/-!
# Sides of a bounded face in the Euclidean plane

Delete the intersection vertices from the topological frontier, then take
its connected components. This definition does not count a point shared by
several circles as a side and makes no angular or combinatorial assumption.
-/
namespace A401663.Plane
open Set
noncomputable section
variable {n : ℕ}

def arc (F : Set X) (i : Fin n) : Set X :=
  {x | x ∈ frontier F ∧ d i x = 1 ∧ ∀ j : Fin n, j ≠ i → d j x ≠ 1}

def regular (n : ℕ) (F : Set X) : Set X := {x | ∃ i : Fin n, x ∈ arc F i}

def pieces (n : ℕ) (F : Set X) : Set (Set X) :=
  connectedComponentIn (regular n F) '' regular n F

def sideNumber (n : ℕ) (F : Set X) : ℕ := (pieces n F).ncard

def cut (S : Set (Fin n)) (i : Fin n) : Set X :=
  {x | d i x = 1 ∧ ∀ j : Fin n, j ≠ i →
    (j ∈ S → d j x < 1) ∧ (j ∉ S → 1 < d j x)}

end
end A401663.Plane
