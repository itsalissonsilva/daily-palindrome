import Std.Tactic.BVDecide

/- A last high stay carry cannot be supported by ordinary growth columns.
   Eleven lanes, with lane zero a free boundary. See THREE_BOUNDARY.md. -/
namespace Continuum.ThreePulse

abbrev W := BitVec 66
def ones : W := 1171221845949812801
def top : W := ones <<< 5
def bitword (x : W) : Prop := x &&& ones = x
def valid (x : W) : Prop :=
  (x &&& top) = 0 ∧ ((x + ones*22) &&& top) = 0
def inner (x : W) : W := x &&& ~~~(63 : W)
def carry (x : W) : W := ((x + ones*22) &&& top) >>> 5
def emit (x : W) : W := x - ((carry x <<< 3) + (carry x <<< 1))

/-- l,h are outgoing stay bits, g is the common outgoing bit at the
    next growth. The calculation of lane zero is discarded. -/
def pair (x y l h g : W) : Prop :=
  let q := x + (x <<< 6)
  let a := q + (l <<< 6)
  let b := q + (h >>> 6)
  let s := emit a + emit b
  bitword l ∧ bitword h ∧ bitword g ∧ (l >>> 60) = 0 ∧ (h >>> 60) = 0 ∧
  inner (carry a) = inner l ∧ inner (carry b) = inner h ∧
  inner (carry (s + (g <<< 6))) = inner g ∧
  ((carry (s + (g >>> 6))) &&& (ones - 1 - (1 <<< 60))) =
    (g &&& (ones - 1 - (1 <<< 60))) ∧
  inner s = inner (y + (g <<< 3) + g)

def tip (x z : W) : Prop := valid x ∧ x >>> 60 = z

set_option maxHeartbeats 40000000
set_option maxRecDepth 16000
theorem no_ordinary_pulse (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16
    l0 h0 g0 l1 h1 g1 l2 h2 g2 l3 h3 g3 l4 h4 g4 l5 h5 g5 l6 h6 g6 l7 h7 g7 l8 h8 g8 l9 h9 g9 l10 h10 g10 l11 h11 g11 l12 h12 g12 l13 h13 g13 l14 h14 g14 l15 h15 g15 : W)
    (a0 : tip x0 4)
    (a1 : tip x1 1)
    (a2 : tip x2 1)
    (a3 : tip x3 4)
    (a4 : tip x4 1)
    (a5 : tip x5 1)
    (a6 : tip x6 4)
    (a7 : tip x7 1)
    (a8 : tip x8 1)
    (a9 : tip x9 4)
    (a10 : tip x10 1)
    (a11 : tip x11 1)
    (a12 : tip x12 4)
    (a13 : tip x13 1)
    (a14 : tip x14 1)
    (a15 : tip x15 4)
    (a16 : tip x16 1)
    (p0 : pair x0 x1 l0 h0 g0)
    (p1 : pair x1 x2 l1 h1 g1)
    (p2 : pair x2 x3 l2 h2 g2)
    (p3 : pair x3 x4 l3 h3 g3)
    (p4 : pair x4 x5 l4 h4 g4)
    (p5 : pair x5 x6 l5 h5 g5)
    (p6 : pair x6 x7 l6 h6 g6)
    (p7 : pair x7 x8 l7 h7 g7)
    (p8 : pair x8 x9 l8 h8 g8)
    (p9 : pair x9 x10 l9 h9 g9)
    (p10 : pair x10 x11 l10 h10 g10)
    (p11 : pair x11 x12 l11 h11 g11)
    (p12 : pair x12 x13 l12 h12 g12)
    (p13 : pair x13 x14 l13 h13 g13)
    (p14 : pair x14 x15 l14 h14 g14)
    (p15 : pair x15 x16 l15 h15 g15)
    (pulse : (l8 >>> 54) = 1) : False := by
  unfold tip valid top ones at a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16
  unfold pair bitword inner emit carry top ones at p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15
  bv_decide (config := { timeout := 180 })

end Continuum.ThreePulse

#print axioms Continuum.ThreePulse.no_ordinary_pulse
