import Std

namespace Continuum.RelayTiming

/-- A normalized four-column center, with low outer x and equal inner y.
    A stay either absorbs both ends or leaves a new center of length four. -/
def Absorb (x y : Nat) := x = 4 ∧ y ≤ 9
def FromTriple (x y : Nat) :=
  x ≤ 8 ∧ ((x ≤ 4 ∧ y = 3*x+1) ∨ (5 ≤ x ∧ y+8 = 3*x))
def Live (x y u v : Nat) :=
  x ≤ 8 ∧ y ≤ 18 ∧ u ≤ 8 ∧ v ≤ 18 ∧
    ((y ≤ 9 ∧ ((u = 2*x+1 ∧ v = 2*y) ∨ (u+2*x+1 = 18 ∧ v+2*y = 18))) ∨
     (10 ≤ y ∧ ((u = 2*x+2 ∧ v+19 = 2*y) ∨ (u+2*x+2 = 18 ∧ v+2*y = 37))))

def First (x y : Nat) := (x = 1 ∧ 10 ≤ y ∧ y ≤ 14) ∨ (x = 6 ∧ 14 ≤ y ∧ y ≤ 18)
def Second (x y : Nat) :=
  (x = 0 ∧ 5 ≤ y ∧ y ≤ 7) ∨ (x = 8 ∧ 2 ≤ y ∧ y ≤ 4) ∨
  (x = 2 ∧ 17 ≤ y ∧ y ≤ 18) ∨ (x = 5 ∧ 10 ≤ y ∧ y ≤ 11)

theorem pull_one {x y u v : Nat} (h : Live x y u v) (a : Absorb u v) : First x y := by
  unfold Live at h
  unfold Absorb at a
  unfold First
  omega

theorem pull_two {x y u v : Nat} (h : Live x y u v) (a : First u v) : Second x y := by
  unfold Live at h
  unfold First at a
  unfold Second
  omega

theorem short {x y : Nat} (h : FromTriple x y) :
    ¬ Absorb x y ∧ ¬ First x y ∧ ¬ Second x y := by
  unfold FromTriple at h
  unfold Absorb First Second
  omega

theorem forced {x y u v : Nat} (h : FromTriple x y) (step : Live x y u v)
    (tail : Second u v) : x = 8 ∧ y = 16 := by
  unfold FromTriple at h
  unfold Live at step
  unfold Second at tail
  omega

theorem fourth {x y u v m n p q : Nat} (h : FromTriple x y)
    (a : Live x y u v) (b : Live u v m n) (c : Live m n p q) (d : Absorb p q) :
    x = 8 ∧ y = 16 ∧ p = 4 ∧ q = 1 := by
  have init := forced h a (pull_two b (pull_one c d))
  unfold Live at a b c
  omega

/-- Four stays after a growth leave room for at most one stay after the next growth. -/
theorem timing (a b c d e f g : Nat)
    (start : 1 ≤ a)
    (s1 : 2*a ≤ b) (s2 : 2*b ≤ c) (s3 : 2*c ≤ d) (s4 : 2*d ≤ e)
    (g1 : f+9=e) (s5 : 2*f ≤ g) : 10 ≤ g := by omega

end Continuum.RelayTiming

#print axioms Continuum.RelayTiming.short
#print axioms Continuum.RelayTiming.fourth
#print axioms Continuum.RelayTiming.timing
