import SharpCheck

/-! Optional execution tests for the search, independent of the theorem imports. -/
open A381700.Sharp

-- Read the suffix of the three-copy example starting with the units digit.
-- State 20 disables the family exception while keeping the same input.
def threeCopiesRoute (start : Nat) :=
  visit 29 [8,5,9,3,6,1,4,0,0,0,7,8,5,9,3,6,1,4,0,0,0,7,8,5,9,3,6,1,4]
    initial start [] 7

#eval show IO Unit from do
  if visit 0 [] initial 0 [] 7 then
    throw (IO.userError "unresolved cutoff accepted")
  if threeCopiesRoute 20 then
    throw (IO.userError "accepted the extremal route without the family exception")
  unless threeCopiesRoute 0 do
    throw (IO.userError "rejected the correctly classified extremal route")
  unless nextPos 19 0 == 9 && nextPos 19 1 == 20 do
    throw (IO.userError "wrong periodic transition")
  unless !goodK 1111 && goodK 1112 && ordinary 0 == 0 do
    throw (IO.userError "wrong multiplier or zero carry")
  IO.println "Route tests passed."
