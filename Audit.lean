import Exterior
import Intersections
import SmallRows
import A390875
import A396967
import A381700
import Faces
import Borders
import ExtraChecks

#print axioms OpenMath.Triangle.parity_table
#print axioms OpenMath.Triangle.halts_even
#print axioms OpenMath.Triangle.no_even_member
#print axioms A396967.at_most_two
#print axioms A396967.of_not_prime_power
#print axioms A396967.of_radicals

/-! Public statements and kernel dependencies for the two notes dated 14 December 2026. -/
#print A381700.Least
#check A381700.bounded
#check A381700.pandigital_multiple
#check A381700.progression
#check A381700.example_270
#check A381700.example_1112
#print axioms A381700.bounded
#print axioms A381700.pandigital_multiple
#print axioms A381700.progression
#print axioms A381700.example_270
#print axioms A381700.example_1112

open A401663
#check table_eq
#check regions
#check digon_formula
#check digon_step
#check digon_odd
#check digon_plateau
#check digon_runs
#print axioms Polar.inside_iff
#print axioms Polar.boundary_iff
#print axioms Polar.chart
#print axioms Polar.chart_inside
#print axioms Polar.chart_boundary
#print axioms Cells.connected_cell
#print axioms Cells.frontier_iff
#print axioms Cells.side_incidence
#print axioms region_iff
#print axioms image_connected
#print axioms arcs_eq
#print axioms table_eq
#print axioms SideCount.counts
#print axioms SideCount.small
#print axioms A401663.maximal_iff
#print axioms count_eq
#print axioms Frame.exists_frame
#print axioms Frame.next_event
#print axioms Frame.formula
#print axioms regions
#print axioms digon_formula
#print axioms digon_step
#print axioms digon_odd
#print axioms digon_plateau
#print axioms digon_runs

/-! The plane definitions, the geometric reduction, and the final theorems. -/
#print Plane.IsFace
#print Plane.regular
#print Plane.pieces
#print Plane.sideNumber
#print Plane.count
#check Plane.piece_iff_edge
#check Plane.count_eq_T
#check Plane.equations
#check Plane.formula
#check Plane.increments
#check Plane.plateau_counterexample
#check Plane.runs
#print axioms block_unique
#print axioms block_of_polar
#print axioms block_realized
#print axioms neighbor_count
#print axioms Plane.face_iff
#print axioms Plane.total_faces
#print axioms Plane.feasible_iff
#print axioms Plane.regular_eq
#print axioms Plane.arc_eq_cut
#print axioms Plane.cut_connected
#print axioms Plane.arc_iff_flip
#print axioms Plane.piece_iff_edge
#print axioms Plane.sides_block
#print axioms Plane.count_eq_T
#print axioms Plane.classification
#print axioms Plane.touches_origin
#print axioms Plane.borders_iff
#print axioms Plane.border_triangle
#print axioms Plane.equations
#print axioms Plane.formula
#print axioms Plane.odd
#print axioms Plane.increments
#print axioms Plane.plateau_counterexample
#print axioms Plane.runs
#print axioms OpenMath.Triangle.receiver_table
#print axioms OpenMath.Triangle.receiver_parity
#print axioms OpenMath.Triangle.modulus2
#print axioms OpenMath.Triangle.example4_table
#print axioms OpenMath.Triangle.example4
#print axioms A396967.residue_iff_large
#print axioms A396967.example6
#print axioms A396967.counterexample10
#print axioms A396967.example30
#print axioms A396967.example60

/-! Display the statements against which the first two papers were checked. -/
#check OpenMath.Triangle.halts_even
#check OpenMath.Triangle.no_even_member
#check A396967.at_most_two
#check A396967.of_radicals
#check A396967.counterexample10
#check Plane.classification
#check Plane.total_faces
#check Plane.touches_origin
#check Plane.border_triangle

/-! The exterior, pairwise intersections and numerical examples for A401663. -/
#print axioms A401663.Plane.exterior_connected
#print axioms A401663.Plane.exterior_component_eq
#print axioms A401663.Plane.unbounded_component_iff
#print axioms A401663.Plane.unique_unbounded_component
#print axioms A401663.Plane.center_det_ne
#print axioms A401663.Plane.center_injective
#print axioms A401663.Plane.center_sum_ne
#print axioms A401663.Plane.center_sum_on
#print axioms A401663.Plane.intersection_eq_sum
#print axioms A401663.Plane.intersection_iff
#print axioms A401663.Plane.unique_nonzero_intersection
#print axioms A401663.Plane.triple_intersection
#print axioms A401663.Plane.six_events
#print axioms A401663.Plane.six_digons
#print axioms A401663.Plane.figure_one
#check A401663.Plane.unique_unbounded_component
#check A401663.Plane.intersection_iff
#check A401663.Plane.triple_intersection
#check A401663.Plane.figure_one
#check A401663.Plane.six_events
