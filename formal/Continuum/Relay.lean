import Std.Tactic.BVDecide

/- A necessary local condition for a period-eight decimal center. Twelve
   independent six-bit lanes. No assumption on the true width of the center.
   The reduction from a padded word to these equations is in the proof note. -/
namespace Continuum.Relay

abbrev W := BitVec 72
def ones : W := 74958198140788019265
def top : W := ones <<< 5
def valid (x : W) : Prop :=
  (x &&& top) = 0 ∧ ((x + (ones * 13)) &&& top) = 0

def outBit (x : W) : W := ((x + (ones * 22)) &&& top) >>> 5
def emit (x : W) : W := x - ((outBit x <<< 3) + (outBit x <<< 1))

/-- l and r are the two packed incoming carry traces, in opposite directions. -/
def strip (x l r : W) : Prop :=
  valid x ∧ l &&& ones = l ∧ r &&& ones = r ∧
  (outBit (x+l) <<< 6) = (l &&& ~~~(1 : W)) ∧
  (outBit (x+r) &&& ~~~(1 : W)) = (r <<< 6) ∧
  (outBit (x+r) &&& 1) = (1 - (l &&& 1))

def grow (x l r : W) : W :=
  emit (x+l) + (emit (x+r) <<< 6) + ((l &&& 1)*9)

def stay (x l r : W) : W := emit (x+l) + emit (x+r)

def block (x0 x1 x2 x3 x4 l0 l1 l2 l3 r0 r1 r2 r3 : W) : Prop :=
  strip x0 l0 r0 ∧ strip x1 l1 r1 ∧ strip x2 l2 r2 ∧ strip x3 l3 r3 ∧
  (l1 &&& 1) = 1 - (l0 &&& 1) ∧ (l3 &&& 1) = 1 - (l2 &&& 1) ∧
  grow x0 l0 r0 = x1 ∧ stay x1 l1 r1 = x2 ∧ (x2 &&& 63) = 9 ∧
  grow x2 l2 r2 = (x3 <<< 6) + 9 ∧ stay x3 l3 r3 = x4

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096
theorem no_four (x0 x1 x2 x3 l0 l1 l2 l3 r0 r1 r2 r3 : W)
    (a : (x0 &&& 63) < 9)
    (u : block x0 x1 x2 x3 x0 l0 l1 l2 l3 r0 r1 r2 r3 ∨
         block x0 x1 x2 x3 (18*ones-x0) l0 l1 l2 l3 r0 r1 r2 r3) : False := by
  unfold block strip valid grow stay emit outBit top ones at u
  bv_decide (config := { timeout := 60 })

theorem no_eight (x0 x1 x2 x3 x4 x5 x6 x7 l0 l1 l2 l3 l4 l5 l6 l7
    r0 r1 r2 r3 r4 r5 r6 r7 : W)
    (a : (x0 &&& 63) < 9)
    (u : block x0 x1 x2 x3 x4 l0 l1 l2 l3 r0 r1 r2 r3)
    (v : block x4 x5 x6 x7 x0 l4 l5 l6 l7 r4 r5 r6 r7 ∨
         block x4 x5 x6 x7 (18*ones-x0) l4 l5 l6 l7 r4 r5 r6 r7) : False := by
  unfold block strip valid grow stay emit outBit top ones at u v
  bv_decide (config := { timeout := 90 })

end Continuum.Relay

#print axioms Continuum.Relay.no_four
#print axioms Continuum.Relay.no_eight
