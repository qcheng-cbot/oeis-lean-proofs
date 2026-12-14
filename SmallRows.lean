import PlanarCounts

/-!
# The numerical examples for A401663

The rows of Figure 1 count bounded components of the circle complement using
the actual number of edges on each boundary. For six circles we also verify
the next event, angular displacement and type change in each case of §3.2.
-/

namespace A401663.Plane
open Real
noncomputable section

/-- Digons, triangles and quadrilaterals in this order. -/
def row (n : ℕ) : ℕ × ℕ × ℕ := (count n 2, count n 3, count n 4)

private lemma row_of_digons {n a b c : ℕ} (hn : 2 ≤ n) (ha : count n 2 = a)
    (hb : 2*b + 4*a = 6*n) (hc : 2*c + 5*n = n*n + 2*a) :
    row n = (a,b,c) := by
  obtain ⟨tri,quad,_⟩ := equations hn
  unfold row
  rw [ha, show count n 3 = b by omega, show count n 4 = c by omega]

/-- The fractions 1/4 and 1/3 bracket 1/π at all three of these scales. -/
private lemma small_frame {n : ℕ} (lo : 5 ≤ n) (hi : n ≤ 7) : Frame n 4 3 1 1 := by
  constructor <;> norm_num <;> first | omega | linarith [pi_gt_three, pi_lt_d6]

/-- Each representative i of the six-circle sweep. The two integers after i
in Next are the index offset and the signed number of half-turns. -/
theorem six_events {i : ℕ} (hi : i < 6) :
    if i < 2 then Next 6 i 4 (-1) ∧ δ 4 (-1) = 4 - π ∧ turn 6 i = 1
    else if i = 2 then Next 6 i 1 0 ∧ δ 1 0 = 1 ∧ turn 6 i = 0
    else Next 6 i (-3) 1 ∧ δ (-3) 1 = π - 3 ∧ turn 6 i = 1 := by
  have f : Frame 6 4 3 1 1 := small_frame (by decide) (by decide)
  have next := f.next_event hi
  have changeType := f.turn_formula hi
  split
  · rw [if_pos (by omega)] at next changeType
    exact ⟨next, by norm_num [δ]; ring, changeType⟩
  split
  · subst i
    norm_num at next changeType
    exact ⟨next, by norm_num [δ], changeType⟩
  · rw [if_neg (by omega), if_pos (by omega)] at next changeType
    exact ⟨next, by norm_num [δ]; ring, changeType⟩

/-- Summing the six type changes gives the actual number of digons.
The sole zero term is the event with initial index 2. -/
theorem six_digons : D 6 = 5 ∧ count 6 2 = 5 := by
  have changes (i : ℕ) (hi : i < 6) : turn 6 i = if i = 2 then 0 else 1 := by
    have event := six_events hi
    split at event
    · rw [if_neg (by omega)]
      exact event.2.2
    split at event
    · rw [if_pos (by assumption)]
      exact event.2.2
    · rw [if_neg (by assumption)]
      exact event.2.2
  have total : D 6 = 5 := by
    calc
      D 6 = ∑ i ∈ Finset.range 6, (if i = 2 then 0 else 1 : ℕ) :=
        Finset.sum_congr rfl (fun i hi => changes i (Finset.mem_range.mp hi))
      _ = 5 := by norm_num [Finset.sum_range_succ]
  exact ⟨total, (equations (n := 6) (by decide)).2.2.trans total⟩

/-- The figure's complete table of planar counts. -/
theorem figure_one :
    row 3 = (3,3,0) ∧ row 4 = (3,6,1) ∧ row 5 = (3,9,3) ∧
    row 6 = (5,8,8) ∧ row 7 = (7,7,14) ∧ row 8 = (7,10,19) := by
  have initial {n : ℕ} (hn : 2 ≤ n) (hi : n ≤ 4) : count n 2 = 3 :=
    (equations hn).2.2.trans (if_pos hi)
  have middle {n : ℕ} (lo : 5 ≤ n) (hi : n ≤ 7) : count n 2 = 2*n-4-3 :=
    formula lo (small_frame lo hi)
  have last : Frame 8 7 3 2 1 := by
    constructor <;> norm_num <;> linarith [pi_gt_three, pi_lt_d6]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals refine row_of_digons (by decide) ?_ (by decide) (by decide)
  · exact initial (by decide) (by decide)
  · exact initial (by decide) (by decide)
  · exact middle (n := 5) (by decide) (by decide)
  · exact six_digons.2
  · exact middle (n := 7) (by decide) (by decide)
  · exact formula (by decide) last

end
end A401663.Plane
