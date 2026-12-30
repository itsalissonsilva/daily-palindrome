import Std

/- Local calculation for a four-pair block starting at B.
   Both reverse inputs at column 9 are allowed independently in each pair. -/
namespace Continuum.CarryHistory

abbrev Row := List Nat
abbrev Input := Fin 4

def digits : Row → Nat → Row
  | [], _ => []
  | x :: xs, c => (x+c)%10 :: digits xs ((x+c)/10)

def pair (p : Row) (s : Input) : Row :=
  let upper := (digits p.reverse (s.val/2)).reverse
  let q := List.zipWith (· + ·) (digits p 0) (1 :: upper)
  List.zipWith (· + ·) (digits q 0) (digits q.reverse (s.val%2)).reverse

def returns (B C D A : Row) (b c d a : Input) (ok : Bool) : Bool :=
  let p := pair B b
  let q := pair p c
  let r := pair q d
  let y := pair r a
  let hit := y[9]? == B[9]?
  (hit == ok) && (!hit || (p == C && q == D && r == A && y == B))

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem low : ∀ (b c d a : Input),
    returns [17,6,11,4,7,2,12,11,9,10] [17,8,17,13,2,9,11,10,4,2]
      [17,13,14,5,14,4,3,6,10,12] [17,5,0,2,1,9,15,18,14,9] b c d a
      (b.val%2 == 0 && c.val%2 == 0 && d.val%2 == 1 && a.val == 1) = true := by
  decide +kernel

theorem high : ∀ (b c d a : Input),
    returns [17,6,11,2,10,16,18,16,5,17] [17,8,17,8,6,17,13,14,6,8]
      [17,13,14,14,10,10,6,0,4,9] [17,5,0,1,13,4,14,12,9,8] b c d a
      (b.val%2 == 1 && c.val%2 == 0 && d.val == 2 && a.val%2 == 1) = true := by
  decide +kernel

theorem highAtC : ∀ (b c d a : Input),
    returns [17,6,11,4,7,2,12,9,1,11] [17,8,17,13,2,9,11,5,2,7]
      [17,13,14,5,14,4,3,14,15,9] [17,5,0,2,1,9,15,17,2,12] b c d a
      (b.val%2 == 0 && c.val%2 == 1 && d.val == 1 && a.val%2 == 0) = true := by
  decide +kernel

end Continuum.CarryHistory

#print axioms Continuum.CarryHistory.low
#print axioms Continuum.CarryHistory.high
#print axioms Continuum.CarryHistory.highAtC
