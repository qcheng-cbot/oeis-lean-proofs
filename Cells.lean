import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Clipped angular rectangles for OEIS A401663

The four consecutive endpoint directions are a < b ≤ c < d, where b and c
are the first and last directions in the block. They may be equal for a
singleton. The open angular cell lies strictly below t-s = π.
-/
namespace A401663.Cells
open Set Real
noncomputable section

def cell (a b c d : ℝ) : Set (ℝ × ℝ) :=
  (Ioo a b ×ˢ Ioo c d) ∩ {x | x.2 - x.1 < π}

variable {a b c d s t : ℝ}

theorem convex_cell (a b c d : ℝ) : Convex ℝ (cell a b c d) := by
  refine ((convex_Ioo a b).prod (convex_Ioo c d)).inter (convex_halfSpace_lt ?_ π)
  exact ((LinearMap.snd ℝ ℝ ℝ) - (LinearMap.fst ℝ ℝ ℝ)).isLinear

private theorem strip_open : IsOpen {x : ℝ × ℝ | x.2 - x.1 < π} :=
  isOpen_lt (continuous_snd.sub continuous_fst) continuous_const

theorem open_cell (a b c d : ℝ) : IsOpen (cell a b c d) :=
  (isOpen_Ioo.prod isOpen_Ioo).inter strip_open

theorem cell_nonempty (hab : a < b) (hcd : c < d) :
    (cell a b c d).Nonempty ↔ c-b < π := by
  constructor
  · rintro ⟨⟨s,t⟩,⟨⟨_,hs⟩,⟨ht,_⟩⟩,hp⟩
    change s < b at hs
    change c < t at ht
    change t-s < π at hp
    linarith
  · intro hp
    obtain ⟨s,hs,hb⟩ := exists_between (max_lt hab (show c-π < b by linarith))
    obtain ⟨ha,he⟩ := max_lt_iff.mp hs
    obtain ⟨t,hc,ht⟩ := exists_between (lt_min hcd (show c < s+π by linarith))
    obtain ⟨hd,hh⟩ := lt_min_iff.mp ht
    exact ⟨(s,t),⟨⟨ha,hb⟩,⟨hc,hd⟩⟩,show t-s < π by linarith⟩

theorem connected_cell (hab : a < b) (hcd : c < d) (hp : c-b < π) :
    IsConnected (cell a b c d) :=
  (convex_cell a b c d).isConnected ((cell_nonempty hab hcd).mpr hp)

theorem chart_domain (hbc : b ≤ c) (h : (s,t) ∈ cell a b c d) :
    s < t ∧ t-s < π :=
  ⟨lt_trans (lt_of_lt_of_le h.1.1.2 hbc) h.1.2.1,h.2⟩

theorem frontier_iff (hab : a < b) (hcd : c < d) (hp : t-s < π) :
    (s,t) ∈ frontier (cell a b c d) ↔
    (s ∈ Icc a b ∧ t ∈ Icc c d) ∧ ¬(s ∈ Ioo a b ∧ t ∈ Ioo c d) := by
  let R := Ioo a b ×ˢ Ioo c d
  have heq : closure R = Icc a b ×ˢ Icc c d := by
    rw [show R = _ by rfl,closure_prod_eq,closure_Ioo hab.ne,closure_Ioo hcd.ne]
  rw [frontier,(open_cell a b c d).interior_eq]
  change (s,t) ∈ closure (cell a b c d) ∧ ¬((s,t) ∈ R ∧ t-s < π) ↔ _
  rw [and_iff_left hp]
  refine and_congr_left' ?_
  change (s,t) ∈ closure (cell a b c d) ↔ (s,t) ∈ Icc a b ×ˢ Icc c d
  rw [← heq]
  constructor
  · exact fun h => closure_mono inter_subset_left h
  · intro h
    refine mem_closure_iff.mpr ?_
    intro U hU hx
    obtain ⟨y,⟨hu,hy⟩,hr⟩ := mem_closure_iff.mp h _ (hU.inter strip_open) ⟨hx,hp⟩
    exact ⟨y,hu,hr,hy⟩


/-- The relatively open side on s=x, omitting the corners and the diagonal. -/
def vertical (a b c d x : ℝ) : Set ℝ :=
  {y | y ∈ Ioo c d ∧ y-x < π ∧ (x,y) ∈ frontier (cell a b c d)}

/-- The relatively open side on t=y, with the same convention. -/
def horizontal (a b c d y : ℝ) : Set ℝ :=
  {x | x ∈ Ioo a b ∧ y-x < π ∧ (x,y) ∈ frontier (cell a b c d)}

private theorem endpoint (hab : a < b) (hx : s=a ∨ s=b) :
    s ∈ Icc a b ∧ s ∉ Ioo a b := by
  rcases hx with rfl | rfl <;> simp [hab.le]

theorem vertical_eq (hab : a < b) (hcd : c < d) (hx : s=a ∨ s=b) :
    vertical a b c d s = Ioo c (min d (s+π)) := by
  ext y
  constructor
  · rintro ⟨⟨hc,hd⟩,hp,_⟩
    exact ⟨hc,lt_min hd (by linarith)⟩
  · rintro ⟨hc,hy⟩
    obtain ⟨hd,hh⟩ := lt_min_iff.mp hy
    have hp : y-s < π := by linarith
    obtain ⟨hu,hv⟩ := endpoint hab hx
    exact ⟨⟨hc,hd⟩,hp,(frontier_iff hab hcd hp).mpr
      ⟨⟨hu,hc.le,hd.le⟩,fun h => hv h.1⟩⟩

theorem horizontal_eq (hab : a < b) (hcd : c < d) (hy : t=c ∨ t=d) :
    horizontal a b c d t = Ioo (max a (t-π)) b := by
  ext x
  constructor
  · rintro ⟨⟨ha,hb⟩,hp,_⟩
    exact ⟨max_lt ha (by linarith),hb⟩
  · rintro ⟨hx,hb⟩
    obtain ⟨ha,hh⟩ := max_lt_iff.mp hx
    have hp : t-x < π := by linarith
    obtain ⟨hu,hv⟩ := endpoint hcd hy
    exact ⟨⟨ha,hb⟩,hp,(frontier_iff hab hcd hp).mpr
      ⟨⟨⟨ha.le,hb.le⟩,hu⟩,fun h => hv h.2⟩⟩

/-- Both inner sides occur. Each outer side occurs exactly when the
corresponding one-direction extension has span below π. -/
theorem side_incidence (hab : a < b) (hcd : c < d) (hp : c-b < π) :
    (vertical a b c d b).Nonempty ∧ (horizontal a b c d c).Nonempty ∧
    ((vertical a b c d a).Nonempty ↔ c-a < π) ∧
    ((horizontal a b c d d).Nonempty ↔ d-b < π) := by
  rw [vertical_eq hab hcd (Or.inr rfl),horizontal_eq hab hcd (Or.inl rfl),
      vertical_eq hab hcd (Or.inl rfl),horizontal_eq hab hcd (Or.inr rfl)]
  simp only [nonempty_Ioo,lt_min_iff,max_lt_iff,hcd,hab,true_and]
  exact ⟨by linarith,by linarith,⟨fun h => by linarith,fun h => by linarith⟩,
    ⟨fun h => by linarith,fun h => by linarith⟩⟩

end
end A401663.Cells
