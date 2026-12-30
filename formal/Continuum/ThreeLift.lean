import Std

/- Local recovery of mixed stays from signed carries in THREE_BOUNDARY.md,
   section 7. The caller supplies growth codes and the two stay additions. -/
namespace Continuum.ThreeLift

def Bit (x : Int) : Prop := 0 ≤ x ∧ x ≤ 1
def Emit (q a f : Int) : Prop :=
  Bit a ∧ Bit f ∧ 0 ≤ q+a-10*f ∧ q+a-10*f ≤ 9
def Code (x d : Int) : Prop :=
  (0 ≤ x ∧ x ≤ 9 ∧ d = 0) ∨ (x = -1 ∧ d = 1) ∨ (x = 10 ∧ d = -1)

theorem mixed_stay (u v dl dr a b f h : Int)
    (left : Code u dl) (right : Code v (-dr))
    (low : Emit (u+v) a f) (high : Emit (u+v) b h)
    (diff : f ≠ h) :
    2*(u+v)+a+b-10*(f+h) = 9 ∧
    a-h-2*dl = f-b-2*dr ∧ a-h-2*dl ≠ 0 := by
  unfold Emit Bit at low high
  have q : u+v = 9 := by omega
  have d : dl = dr := by
    unfold Code at left right
    omega
  omega

theorem ordinary (a b f h : Int)
    (ha : Bit a) (hb : Bit b) (hh : Bit h)
    (same : a-h = f-b) (live : a-h ≠ 0) : f ≠ h := by
  unfold Bit at *
  omega

theorem zero_pair (r s k : Int)
    (hr : 0 ≤ r ∧ r ≤ 8) (hs : 0 ≤ s ∧ s ≤ 8)
    (zero : (2*(r+s)+k-k)%9 = 0) : (r = 0 ↔ s = 0) := by
  omega

theorem invert (p f b u parity : Int)
    (hf : Bit f) (hb : Bit b) (hu : u = p+f-10*b)
    (hp : p%2 = parity) (mix : f ≠ b → p = 9)
    (bound : 0 ≤ p ∧ p ≤ 18) :
    f = (u-parity)%2 ∧ b = (if u = -1 then 1 else if u = 10 then 0 else f) ∧
    p = u-f+10*b := by
  unfold Bit at *
  constructor
  · omega
  constructor
  · split
    · omega
    · split <;> omega
  · omega

end Continuum.ThreeLift

#print axioms Continuum.ThreeLift.mixed_stay
#print axioms Continuum.ThreeLift.ordinary
#print axioms Continuum.ThreeLift.zero_pair
#print axioms Continuum.ThreeLift.invert
