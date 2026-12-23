import A381700

/-!
# Lower bounds for OEIS A381700

This file is a supplement to A381700.lean. The explicit least multipliers
are verified by the Lean kernel. The full enumeration is separate.
-/
namespace A381700.Sharp
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000

/-- The introductory example and the earlier, nonminimal multiplier. -/
theorem example_16 : Least 16 26 :=
  least_of_check (by decide) (by decide +kernel)

theorem works_5609 : Eligible 42941736805 5609 := by decide

/-- A final zero carry must not contribute the digit zero. -/
theorem no_padding : ¬ Eligible 102 6 := by decide

/-- The example Charles R. Greathouse IV gave in revision 44. -/
theorem example_1454 : Least 1749023865 1454 :=
  least_of_check (by decide) (by decide +kernel)

/-- Two copies of the block 00041639587, omitting initial zeros. -/
theorem example_2332 : Least 4163958700041639587 2332 :=
  least_of_check (by decide) (by decide +kernel)

#print axioms example_1454
#print axioms example_2332
end A381700.Sharp
