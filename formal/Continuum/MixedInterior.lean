import Std.Tactic.BVDecide

/- Local obstruction at the last mismatch with the four-periodic mixed
   interior. See research/SELF_SIMILAR_INTERIORS.md for the reduction.
   Fourteen six-bit lanes, low position first. -/
namespace Continuum.MixedInterior

abbrev W := BitVec 84
def ones : W := 307028779584667726909505
def top : W := ones <<< 5
def valid (x : W) : Prop :=
  (x &&& top) = 0 ∧ ((x + ones*13) &&& top) = 0

def outBit (x : W) : W := ((x + ones*22) &&& top) >>> 5
def emit (x : W) : W := x - ((outBit x <<< 3) + (outBit x <<< 1))

/-- Boundary inputs are free at both ends. -/
def strip (x l r : W) : Prop :=
  valid x ∧ l &&& ones = l ∧ r &&& ones = r ∧
  (outBit (x+l) <<< 6) = (l &&& ~~~(1 : W)) ∧
  (outBit (x+r) &&& ~~~(1 : W)) = (r <<< 6)

def pair (x q y l r a b d : W) : Prop :=
  strip x l r ∧ strip q a b ∧ d ≤ 9 ∧
  q = emit (x+l) + (emit (x+r) <<< 6) + d ∧
  y = emit (q+a) + emit (q+b)

def tile0 : W := 5584548336705
def tile1 : W := 40416819069510
def tile2 : W := 22348008018765
def tile3 : W := 637953676425

/-- Phase is the index of the first of five positions being compared. -/
def segment (x phase : W) : W := (x >>> (phase * 6)) &&& 1073741823
def tail (x ref phase : W) : Prop := x >>> 60 = segment ref phase >>> 6
def extendsLeft (x ref phase : W) : Prop := x >>> 54 = segment ref phase

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192
theorem rigid (x0 x1 x2 x3 q0 q1 q2 q3 l0 l1 l2 l3 r0 r1 r2 r3
    a0 a1 a2 a3 b0 b1 b2 b3 d0 d1 d2 d3 phase : W)
    (p : phase ≤ 3)
    (u0 : pair x0 q0 x1 l0 r0 a0 b0 d0)
    (u1 : pair x1 q1 x2 l1 r1 a1 b1 d1)
    (u2 : pair x2 q2 x3 l2 r2 a2 b2 d2)
    (u3 : pair x3 q3 x0 l3 r3 a3 b3 d3)
    (m0 : tail x0 tile0 phase) (m1 : tail x1 tile1 phase)
    (m2 : tail x2 tile2 phase) (m3 : tail x3 tile3 phase) :
    extendsLeft x0 tile0 phase ∧ extendsLeft x1 tile1 phase ∧
    extendsLeft x2 tile2 phase ∧ extendsLeft x3 tile3 phase := by
  unfold pair strip valid emit outBit top ones at u0 u1 u2 u3
  unfold tail segment tile0 at m0
  unfold tail segment tile1 at m1
  unfold tail segment tile2 at m2
  unfold tail segment tile3 at m3
  unfold extendsLeft segment tile0 tile1 tile2 tile3
  bv_decide (config := { timeout := 90 })

end Continuum.MixedInterior

#print axioms Continuum.MixedInterior.rigid
