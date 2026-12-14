import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases

/-!
# OEIS A390875: termination of triangle parity routing at even moduli

Run the update without absorbing at zero. The least positive time at which
the active entry is zero is precisely the time at which the stated process
stops. Reducing the unrestricted dynamics modulo two gives a short explicit
period. For a fixed itinerary the updates are injective.
-/

namespace OpenMath.Triangle

abbrev Node := Fin 3
abbrev Rule := Node → Bool
abbrev State (k : ℕ) := Node × (Node → ZMod k)

/-- A true rule bit sends even values to the successor and odd values to
the predecessor. A false bit exchanges the directions. -/
def destination (r : Rule) (i : Node) (a : ℕ) : Node :=
  if (a % 2 == 0) == r i then i + 1 else i + 2

theorem destination_ne (r : Rule) (i : Node) (a : ℕ) : destination r i a ≠ i := by
  unfold destination
  split <;> fin_cases i <;> decide

variable {k : ℕ}

/-- A transfer keeps the sender's value and adds it to the receiver's. -/
def send (i j : Node) (v : Node → ZMod k) : Node → ZMod k :=
  fun t => if t = j then v j + v i else v t

def step (r : Rule) (s : State k) : State k :=
  let j := destination r s.1 (s.2 s.1).val
  (j, send s.1 j s.2)

def run (k : ℕ) (r : Rule) (i : Node) (n : ℕ) : State k :=
  (step r)^[n] (i, fun _ => 1)

theorem run_zero (r : Rule) (i : Node) : run k r i 0 = (i, fun _ => 1) := rfl

theorem run_succ (r : Rule) (i : Node) (n : ℕ) :
    run k r i (n+1) = step r (run k r i n) :=
  Function.iterate_succ_apply' _ _ _

/-- Twenty-four finite checks: eight rules and three initial nodes. -/
theorem parity_table : ∀ (r : Rule) (i : Node), run 2 r i 10 = run 2 r i 1 := by
  decide

/-- Project the active node and all three residues to the two-state alphabet. -/
def project (s : State k) : State 2 :=
  (s.1, fun t => ((s.2 t).val : ZMod 2))

variable [NeZero k] (hk : 2 ∣ k) (r : Rule) (i : Node)

include hk in
private lemma step_project (s : State k) :
    project (step r s) = step r (project s) := by
  have ha (x y : ZMod k) : ((x+y).val : ZMod 2) = (x.val : ZMod 2) + y.val := by
    apply ZMod.val_injective 2
    simp only [ZMod.val_natCast, ZMod.val_add, Nat.mod_mod_of_dvd _ hk, ← Nat.add_mod]
  simp only [step, project, destination, ZMod.val_natCast, Nat.mod_mod]
  refine Prod.ext ?_ ?_
  · rfl
  funext t
  simp only [send]
  split <;> split <;> first | exact ha _ _ | rfl

include hk in
private lemma run_project (n : ℕ) : project (run k r i n) = run 2 r i n := by
  induction n with
  | zero =>
    have hone : k ≠ 1 := by omega
    simp [run_zero, project, ZMod.val_one'' hone]
  | succ n ih => rw [run_succ, step_project hk, ih, ← run_succ]

private lemma parity_nine (n : ℕ) (hn : 1 ≤ n) : run 2 r i (n+9) = run 2 r i n := by
  induction n, hn using Nat.le_induction with
  | base => exact parity_table r i
  | succ n _ ih =>
    rw [show n + 1 + 9 = n + 9 + 1 by omega, run_succ, ih, ← run_succ]

private lemma parity_schedule (n d : ℕ) (hn : 1 ≤ n) :
    run 2 r i (n+9*d) = run 2 r i n := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show n+9*(d+1) = n+9*d+9 by omega, parity_nine r i (n+9*d) (by omega), ih]

include hk in
private lemma active_shift (n d : ℕ) (hn : 1 ≤ n) :
    (run k r i (n+9*d)).1 = (run k r i n).1 := by
  change (project (run k r i (n+9*d))).1 = (project (run k r i n)).1
  rw [run_project hk, run_project hk, parity_schedule r i n d hn]

omit [NeZero k] in
/-- A prescribed transfer is injective because the sender is unchanged. -/
private lemma send_injective (x y : Node) (hne : y ≠ x) :
    Function.Injective (send (k := k) x y) := by
  intro v w h
  have hx : v x = w x := by simpa [send, hne.symm] using congrFun h x
  funext t
  by_cases ht : t = y
  · subst t
    simpa [send, hx] using congrFun h y
  · simpa [send, ht] using congrFun h t

omit [NeZero k] in
private lemma values_step (n : ℕ) :
    (run k r i (n+1)).2 =
      send (run k r i n).1 (run k r i (n+1)).1 (run k r i n).2 := by
  rw [run_succ]
  rfl

omit [NeZero k] in
private lemma active_ne (n : ℕ) : (run k r i (n+1)).1 ≠ (run k r i n).1 := by
  rw [run_succ]
  exact destination_ne _ _ _

include hk in
private lemma rewind (m d : ℕ)
    (heq : (run k r i (1+m+9*d)).2 = (run k r i (1+m)).2) :
    (run k r i (1+9*d)).2 = (run k r i 1).2 := by
  induction m with
  | zero => exact heq
  | succ m ih =>
    apply ih
    rw [show 1+(m+1)+9*d = 1+m+9*d+1 by omega, show 1+(m+1) = 1+m+1 by omega,
      values_step, values_step, active_shift hk r i (1+m) d (by omega),
      show 1+m+9*d+1 = 1+m+1+9*d by omega, active_shift hk r i (1+m+1) d (by omega)] at heq
    exact send_injective _ _ (active_ne r i (1+m)) heq

/-- On a fixed parity class fewer than k possible values are needed per node. -/
private def code (v : Node → ZMod k) : Node → Fin (k/2) :=
  fun j => ⟨(v j).val / 2, by have := (v j).val_lt; omega⟩

include hk in
private lemma code_inj (a b : State k)
    (hp : project a = project b) (he : code hk a.2 = code hk b.2) : a.2 = b.2 := by
  funext j
  apply ZMod.val_injective k
  have hp' := congrArg ZMod.val (congrFun (congrArg Prod.snd hp) j)
  simp only [project, ZMod.val_natCast] at hp'
  have he' : (a.2 j).val / 2 = (b.2 j).val / 2 := congrArg Fin.val (congrFun he j)
  omega

include hk in
private lemma first_return :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ (k/2)^3 ∧
      (run k r i (1+9*d)).2 = (run k r i 1).2 := by
  let f : Fin ((k/2)^3+1) → (Node → Fin (k/2)) :=
    fun t => code hk (run k r i (1+9*t.val)).2
  obtain ⟨x, y, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by
    simp [Node])
  obtain ⟨x, y, hxy, he⟩ :
      ∃ x y : Fin ((k/2)^3+1), x.val < y.val ∧ f x = f y := by
    rcases lt_or_gt_of_ne hne with h|h
    · exact ⟨x,y,h,he⟩
    · exact ⟨y,x,h,he.symm⟩
  refine ⟨y.val-x.val, by omega, by omega, ?_⟩
  apply rewind hk r i (9*x.val)
  rw [show 1+9*x.val + 9*(y.val-x.val) = 1+9*y.val by omega]
  apply code_inj hk _ _ _ he.symm
  rw [run_project hk, run_project hk, parity_schedule r i 1 y.val (by decide),
    parity_schedule r i 1 x.val (by decide)]

include hk in
private lemma ones_return :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ (k/2)^3 ∧ (run k r i (9*d)).2 = fun _ => 1 := by
  obtain ⟨d, hd, hD, he⟩ := first_return hk r i
  refine ⟨d,hd,hD,?_⟩
  rw [add_comm 1, values_step, values_step r i 0, add_comm (9*d) 1,
    active_shift hk r i 1 d (by decide)] at he
  have hne := active_ne (k := k) r i (9*d)
  rw [add_comm (9*d) 1, active_shift hk r i 1 d (by decide)] at hne
  exact send_injective _ _ hne he

omit [NeZero k] in
private lemma before_ones (n : ℕ) (ho : (run k r i (n+1)).2 = fun _ => 1) :
    (run k r i n).2 (run k r i (n+1)).1 = 0 := by
  rw [values_step] at ho
  have hs := congrFun ho (run k r i n).1
  have ht := congrFun ho (run k r i (n+1)).1
  simp only [send, if_neg (active_ne (k := k) r i n).symm] at hs
  simpa [send, hs] using ht

/-- The active node at time n has just obtained zero. -/
def hit (k : ℕ) (r : Rule) (i : Node) (n : ℕ) : Prop :=
  (run k r i n).2 (run k r i n).1 = 0

omit [NeZero k] in
private lemma previous_hit (hn : 1 < k) (n : ℕ) (j : Node)
    (hz : (run k r i n).2 j = 0) :
    ∃ t, 1 ≤ t ∧ t ≤ n ∧ hit k r i t := by
  induction n with
  | zero =>
    change (1 : ZMod k) = 0 at hz
    have hval := congrArg ZMod.val hz
    rw [ZMod.val_one'' (by omega), ZMod.val_zero] at hval
    contradiction
  | succ n ih =>
    by_cases he : j = (run k r i (n+1)).1
    · exact ⟨n+1, Nat.succ_pos _, le_rfl, by rw [he] at hz; exact hz⟩
    rw [values_step] at hz
    simp only [send, if_neg he] at hz
    obtain ⟨t, ht, htn, hh⟩ := ih hz
    exact ⟨t, ht, by omega, hh⟩

omit [NeZero k] in
/-- Every positive even modulus halts before step 9(k/2)³, for every rule
and every initial active node. The stopping time is the first hit. -/
theorem halts_even (k : ℕ) (hpos : 0 < k) (heven : 2 ∣ k) (r : Rule) (i : Node) :
    ∃ t : ℕ, 1 ≤ t ∧ t < 9 * (k/2)^3 ∧ hit k r i t ∧
      ∀ s : ℕ, 1 ≤ s → s < t → ¬ hit k r i s := by
  classical
  letI : NeZero k := ⟨hpos.ne'⟩
  obtain ⟨d, hd, hD, ho⟩ := ones_return heven r i
  rw [show 9*d = 9*d-1+1 by omega] at ho
  obtain ⟨t, ht, htt, hh⟩ :=
    previous_hit r i (by omega) (9*d-1) _ (before_ones r i (9*d-1) ho)
  have hex : ∃ j : ℕ, 1 ≤ j ∧ hit k r i j := ⟨t, ht, hh⟩
  have hs := Nat.find_spec hex
  have hb : Nat.find hex ≤ t := Nat.find_min' hex ⟨ht, hh⟩
  exact ⟨Nat.find hex, hs.1, by omega, hs.2,
    fun s hs hlt hhit => Nat.find_min hex hlt ⟨hs, hhit⟩⟩

/-- Membership for an arbitrary initial active node. -/
def member (k : ℕ) (i : Node) : Prop :=
  0 < k ∧ ∃ r : Rule, ∀ t : ℕ, 1 ≤ t → ¬ hit k r i t

omit [NeZero k] in
/-- The empirical exclusion stated in OEIS A390875. -/
theorem no_even_member (k : ℕ) (i : Node) (heven : 2 ∣ k) : ¬ member k i := by
  rintro ⟨hpos, r, hr⟩
  obtain ⟨t, ht, _, hh, _⟩ := halts_even k hpos heven r i
  exact hr t ht hh

end OpenMath.Triangle
