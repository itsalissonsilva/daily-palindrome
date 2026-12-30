import Std

/- Coded second and third mirror sums at a growth input.
   See research/THREE_BOUNDARY.md for the reduction to these local equations. -/
namespace Continuum.OuterTriple

def Live (x : Int) : Prop := 3 ≤ x ∧ x ≤ 8 ∧ x ≠ 7
def Bit (b : Int) : Prop := 0 ≤ b ∧ b ≤ 1
def Edge (x b z : Int) : Prop :=
  Live x ∧ Live z ∧ Bit b ∧
  ((2*x-4+b = z ∧ z ≤ 8) ∨ (2*x-4+b = z+9))

theorem next_rule (x b z : Int) (h : Edge x b z) :
    (x = 3 ∧ z = 3 ∧ b = 1) ∨
    (x = 4 ∧ z = 4 ∧ b = 0) ∨
    (x = 4 ∧ z = 5 ∧ b = 1) ∨
    (x = 5 ∧ z = 6 ∧ b = 0) ∨
    (x = 6 ∧ z = 8 ∧ b = 0) ∨
    (x = 8 ∧ z = 3 ∧ b = 0) ∨
    (x = 8 ∧ z = 4 ∧ b = 1) := by
  unfold Edge Live Bit at h
  by_cases a : x ≤ 3
  · exact Or.inl (by omega)
  right
  by_cases a4 : x = 4
  · by_cases h0 : b = 0
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
  right
  right
  by_cases a5 : x = 5
  · exact Or.inl (by omega)
  right
  by_cases a6 : x = 6
  · exact Or.inl (by omega)
  right
  omega

def Third (x v b h y : Int) : Prop :=
  -1 ≤ v ∧ v ≤ 10 ∧ Bit h ∧
  ((b = 1 ∧ 10 ≤ x+v+h ∧ y = 2*(x+v)-19+h) ∨
   (b = 0 ∧ x+v+h ≤ 9 ∧
     ((x+v = 9 ∧ y = 9) ∨ (x+v ≤ 8 ∧ y = 2*(x+v)+1+h))))

def LowCode (y v : Int) : Prop :=
  (y < 9 ∧ v = y) ∨ (y > 9 ∧ v = y-9) ∨ (y = 9 ∧ (v = 9 ∨ v = 10))

theorem start (v w u h k l a b c : Int)
    (ab : Third 4 v 1 h a) (av : LowCode a w)
    (bc : Third 5 w 0 k b) (bv : LowCode b u)
    (cd : Third 6 u 0 l c) :
    v = 5 ∧ w = 0 ∧ a = 0 ∧ (b = 11 ∨ b = 12) ∧ h = 1 := by
  unfold Third Bit at ab bc cd
  unfold LowCode at av bv
  omega

theorem finish (b u c v h k a : Int)
    (hb : b = 11 ∨ b = 12) (bu : LowCode b u)
    (cd : Third 6 u 0 h c) (cv : LowCode c v)
    (da : Third 8 v 1 k a) (survive : a ≤ 14) :
    b = 11 ∧ c = 17 ∧ v = 8 ∧ h = 0 ∧ (a = 13 ∨ a = 14) := by
  unfold Third Bit at cd da
  unfold LowCode at bu cv
  omega

theorem hold (v h y w : Int) (hv : 0 ≤ v)
    (ab : Third 4 v 0 h y) (out : LowCode y w) (live : w ≤ 5) :
    v < w := by
  unfold Third Bit at ab
  unfold LowCode at out
  omega

end Continuum.OuterTriple
#print axioms Continuum.OuterTriple.next_rule
#print axioms Continuum.OuterTriple.start
#print axioms Continuum.OuterTriple.finish
#print axioms Continuum.OuterTriple.hold
