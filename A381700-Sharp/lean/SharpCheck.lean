import Init

/-!
The deterministic finite calculation for A381700. The soundness proof
is separate. Digits are read from the units place upwards. The entry
at k=1 records the input digit set. Order is descending, starting with k = 2331.
-/
namespace A381700.Sharp

abbrev Row := Array UInt32
def bound : UInt32 := 2331
def initial : Row := Array.replicate 2331 0

def ordinary (n : Nat) : UInt32 :=
  if n = 0 then 0 else
    ordinary (n/10) ||| ((1:UInt32) <<< (n%10).toUInt32)
termination_by n
decreasing_by omega

def masks : Row := Array.ofFn fun i : Fin 2332 => ordinary i.val

@[inline] def goodK (k : UInt32) : Bool := (masks[k.toNat]! &&& (1020:UInt32)) != 0

-- Encode the carry and the set of digits already output as 1024*carry+mask.
@[inline] def advance (x d k : UInt32) : UInt32 :=
  let t := x / 1024 + k*d
  (t / 10) * 1024 + ((x % 1024) ||| ((1:UInt32) <<< (t%10)))

theorem count_down (i : UInt32) (h : ¬i.toNat = 0) : (i-1).toNat < i.toNat := by
  have ho : (1:UInt32).toNat = 1 := rfl
  rw [UInt32.toNat_sub_of_le i 1 (by rw [UInt32.le_iff_toNat_le]; omega)]
  omega

-- An empty array signals an already complete set of ten output digits.
def fill (a : Row) (d : UInt32) (i : UInt32) (s : Row) : Row :=
  if h : i.toNat=0 then s else
    let x := advance a[(bound-i).toNat]! d i
    if x%1024 == 1023 && goodK i then #[] else
      fill a d (i-1) (s.push x)
termination_by i.toNat
decreasing_by exact count_down i h

def step (a : Row) (d : Nat) : Row :=
  fill a d.toUInt32 bound (Array.mkEmpty a.size)

-- At a terminal node the unpadded digits of the final carry are included.
def finish (a : Row) (need i : UInt32) : Bool :=
  if h : i.toNat=0 then false else
    let x := a[(bound-i).toNat]!
    let haveDigits := (x%1024) ||| masks[(x/1024).toNat]!
    if (haveDigits &&& need) == need && goodK i then true else
      finish a need (i-1)
termination_by i.toNat
decreasing_by exact count_down i h

def sameCarry (a b : Row) (i : UInt32) : Bool :=
  if h : i.toNat=0 then true else
    if a[(bound-i).toNat]! / 1024 == b[(bound-i).toNat]! / 1024 then
      sameCarry a b (i-1)
    else false
termination_by i.toNat
decreasing_by exact count_down i h

-- The exceptional inputs consist of at least two copies of the
-- 11-place block 00041639587. State p is a prefix length (units first).
-- 20 is the dead state, 19 is accepting. Advancing once from 19
-- restarts at position 9, a difference of one full block.
def target (p : Nat) : Nat := 4163958700041639587 / 10^p

def nextPos (p d : Nat) : Nat :=
  if p < 20 then
    if d = target p % 10 then (if p = 19 then 9 else p+1) else 20
  else 20

abbrev Trace := List (Row × Nat)

def repeated (a : Row) (p : Nat) (history : Trace) : Bool :=
  history.any fun b => p == b.2 && a[2330]! == b.1[2330]! && sameCarry a b.1 bound

-- A nonempty route splits the work across jobs. Without a prescribed
-- next digit, all ten digits must pass. Exhausting the fuel is a failure
-- unless all strict continuations have already been eliminated.
def visit (fuel : Nat) (route : List Nat) (a : Row) (p : Nat) (history : Trace) (d : Nat) : Bool :=
  let b := step a d
  if b.isEmpty then true else
    let q := nextPos p d
    (d == 0 || q == 19 || finish b b[2330]! bound) &&
      (repeated b q history ||
        match fuel with
        | 0 => false
        | f+1 =>
          match route with
          | [] => (List.range 10).all (visit f [] b q ((b,q)::history))
          | h::t => visit f t b q ((b,q)::history) h)

@[noinline] def shard (units tens hundreds : Nat) : Bool :=
  visit 63 [tens,hundreds] initial 0 [] units

end A381700.Sharp
