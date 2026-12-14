import Angles

/-!
# Admissible angular blocks for the circle arrangement
-/
namespace A401663
open Real
variable {n : ℕ}

/-- All directions from `i` to `j`, going counterclockwise. -/
def block (i j : Fin n) : Set (Fin n) := {k | w i k ≤ w i j}

/-- The empty pattern, or a block of angular width less than π. -/
def Feasible (S : Set (Fin n)) : Prop :=
  S = ∅ ∨ ∃ i j : Fin n, w i j < π ∧ S = block i j

end A401663
