import Angles
import Cells
import Polar

/-!
# Clipped angular cells for the actual directions in A401663

Normalize the first direction of each block to angle zero. Find the
preceding and following gaps, count the nonempty sides of the cell
(frontier in the angular chart), and connect them to the global counts.
The two inner segments at a singleton are counted as one circular arc.
-/

namespace A401663
open Real Cells
open scoped Classical
noncomputable section
variable {n : ℕ}

def gap (f : Fin n → ℝ) : ℝ :=
  let s := Finset.univ.filter (fun i => 0 < f i)
  if h : s.Nonempty then f (Finset.exists_min_image s f h).choose else 0

lemma gap_spec (hn : 2 ≤ n) (f : Fin n → ℝ) (h : Function.Injective f)
    (h0 : ∀ i, 0 ≤ f i) :
    (∃ i, f i = gap f) ∧ 0 < gap f ∧ ∀ i, 0 < f i → gap f ≤ f i := by
  let s := Finset.univ.filter (fun i => 0 < f i)
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have e : s.Nonempty := by
    by_cases hi : 0 < f i
    · exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    have hj : 0 < f j := by
      by_contra! h'
      have eq := h (show f i = f j by linarith [h0 i,h0 j])
      exact (show i ≠ j by simp [i,j]) eq
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  let m := Finset.exists_min_image s f e
  have spec := m.choose_spec
  have eq : gap f = f m.choose := by unfold gap; dsimp only; rw [dif_pos e]
  rw [eq]
  exact ⟨⟨_,rfl⟩,(Finset.mem_filter.mp spec.1).2,fun k hk =>
    spec.2 k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩)⟩

def before (i : Fin n) := gap (fun k => w k i)
def after (j : Fin n) := gap (w j)

lemma left_criterion (hn : 2 ≤ n) (i j : Fin n) :
    SideCount.leftExt w i j ↔ w i j - (-before i) < π := by
  unfold before
  obtain ⟨⟨a,ea⟩,pos,lb⟩ := gap_spec hn _ (col i) (fun k => (spec k i).2.1)
  rw [← ea] at pos lb ⊢
  obtain ⟨p,hp⟩ := (spec i j).1
  constructor
  · rintro ⟨k,hk,lt⟩
    obtain ⟨q,hq⟩ := (spec k j).1
    have e : w k i = w k j - w i j :=
      eq_of_lift ⟨q-p,by push_cast; linarith⟩ (by linarith)
        (by linarith [pi_pos,(spec i j).2.1])
    have := lb k (by linarith)
    linarith
  · intro lt
    obtain ⟨q,hq⟩ := (spec a i).1
    have e : w a j = w a i + w i j :=
      eq_of_lift ⟨q+p,by push_cast; linarith⟩ (by linarith [(spec i j).2.1])
        (by linarith [pi_pos])
    exact ⟨a,by linarith,by linarith⟩

lemma right_criterion (hn : 2 ≤ n) (i j : Fin n) :
    SideCount.rightExt w i j ↔ w i j + after j - 0 < π := by
  unfold after
  obtain ⟨⟨a,ea⟩,pos,lb⟩ := gap_spec hn _ (row j) (fun k => (spec j k).2.1)
  rw [← ea] at pos lb ⊢
  obtain ⟨p,hp⟩ := (spec i j).1
  constructor
  · rintro ⟨k,hk,lt⟩
    obtain ⟨q,hq⟩ := (spec i k).1
    have e : w j k = w i k - w i j :=
      eq_of_lift ⟨q-p,by push_cast; linarith⟩ (by linarith)
        (by linarith [pi_pos,(spec i j).2.1])
    have := lb k (by linarith)
    linarith
  · intro lt
    obtain ⟨q,hq⟩ := (spec j a).1
    have e : w i a = w i j + w j a :=
      eq_of_lift ⟨q+p,by push_cast; linarith⟩ (by linarith [(spec i j).2.1])
        (by linarith [pi_pos])
    exact ⟨a,by linarith,by linarith⟩

def region (i j : Fin n) := cell (-before i) 0 (w i j) (w i j + after j)

lemma gaps (hn : 2 ≤ n) (i j : Fin n) : -before i < 0 ∧ w i j < w i j + after j :=
  ⟨neg_lt_zero.mpr (gap_spec hn _ (col i) (fun k => (spec k i).2.1)).2.1,
    lt_add_of_pos_right _ (gap_spec hn _ (row j) (fun k => (spec j k).2.1)).2.1⟩

lemma region_iff (hn : 2 ≤ n) (i j : Fin n) : (region i j).Nonempty ↔ w i j < π := by
  obtain ⟨l,r⟩ := gaps hn i j
  simpa only [sub_zero] using cell_nonempty l r

/-- Undo the angular normalization and map the chart to the plane. -/
def inPlane (i : Fin n) (z : ℝ × ℝ) : ℝ × ℝ :=
  Polar.polar (Polar.back z.1 z.2).1 ((Polar.back z.1 z.2).2 + i.val)

theorem image_connected (hn : 2 ≤ n) {i j : Fin n} (h : w i j < π) :
    IsConnected (inPlane i '' region i j) := by
  have hc := (convex_cell _ _ _ _).isConnected ((region_iff hn i j).mpr h)
  have e : Continuous (inPlane i) := by unfold inPlane Polar.polar Polar.back; fun_prop
  exact hc.image _ e.continuousOn

/-- The count in chart coordinates. The inner vertical and horizontal sides
meet as one smooth arc exactly when the inner directions agree. -/
def arcs (a b c d : ℝ) : ℕ :=
  (if (vertical a b c d b).Nonempty then 1 else 0) +
  (if (horizontal a b c d c).Nonempty ∧ b ≠ c then 1 else 0) +
  (if (vertical a b c d a).Nonempty then 1 else 0) +
  (if (horizontal a b c d d).Nonempty then 1 else 0)

theorem arcs_eq (hn : 2 ≤ n) {i j : Fin n} (h : w i j < π) :
    arcs (-before i) 0 (w i j) (w i j + after j) = SideCount.sides w i j := by
  obtain ⟨l,r⟩ := gaps hn i j
  obtain ⟨v,t,lv,rv⟩ := side_incidence l r (by rwa [sub_zero])
  have e : 0 = w i j ↔ i = j :=
    ⟨fun a => row i ((diag i).trans a),by rintro rfl; exact (diag i).symm⟩
  unfold arcs SideCount.sides
  simp only [v,t,lv,rv,← left_criterion hn,← right_criterion hn,true_and,if_true,ne_eq,e]
  by_cases hij : i = j <;> simp [hij]

theorem table_eq (hn : 2 ≤ n) (k : ℕ) :
    (Finset.univ.filter (fun p : Fin n × Fin n =>
      (region p.1 p.2).Nonempty ∧
      arcs (-before p.1) 0 (w p.1 p.2) (w p.1 p.2 + after p.2) = k)).card = T n k := by
  unfold T SideCount.T
  congr 1
  apply Finset.filter_congr
  intro p _
  rw [region_iff hn]
  exact and_congr_right (fun h => by rw [arcs_eq hn h])

end
end A401663
