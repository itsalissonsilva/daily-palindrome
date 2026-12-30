import Std

/- The local obstruction to an empty reduced center. Indices increase from
   the middle towards one end. The reduction to these equations is in
   research/REGENERATION_ANCESTRY.md. -/

namespace Continuum.Regeneration

def Bit (x : Int) : Prop := 0 ≤ x ∧ x ≤ 1

/-- Growth codes for the two orientations of a position. -/
def Partner (u v : Int) : Prop :=
  (0 ≤ u ∧ u ≤ 9 ∧ v = u) ∨ (u = -1 ∧ v = 10) ∨ (u = 10 ∧ v = -1)

/-- A paired stay column with incoming bits a,e and outgoing bits f,b. -/
def Stay (q y a e f b : Int) : Prop :=
  Bit a ∧ Bit e ∧ Bit f ∧ Bit b ∧
  0 ≤ q+a-10*f ∧ q+a-10*f ≤ 9 ∧ 0 ≤ q+e-10*b ∧ q+e-10*b ≤ 9 ∧
  y = 2*q+a+e-10*(f+b)

theorem first (u1 v1 u2 v2 a b g : Int)
    (p1 : Partner u1 v1) (p2 : Partner u2 v2)
    (c : Stay (2*u1) 14 a a g g)
    (d : Stay (v1+u2) 11 b g a a) :
    a = 1 ∧ b = 0 ∧ g = 1 ∧ u1 = 8 ∧ v2 = 7 := by
  unfold Partner at p1 p2
  unfold Stay Bit at c d
  omega

theorem next (u3 v3 a b : Int) (p : Partner u3 v3)
    (c : Stay (7+u3) 9 a 1 0 b) :
    a = 0 ∧ b = 1 ∧ v3 = 2 := by
  unfold Partner at p
  unfold Stay Bit at c
  omega

theorem flank (u4 v4 a b : Int) (p : Partner u4 v4)
    (c : Stay (2+u4) 3 a 1 0 b) :
    a = 0 ∧ b = 0 ∧ v4 = 10 := by
  unfold Partner at p
  unfold Stay Bit at c
  omega

/-- A GS image with these four prescribed central sums forces the fifth. -/
theorem fifth_forced (u1 v1 u2 v2 u3 v3 u4 v4 u5 v5 : Int)
    (g f1 f2 f3 f4 f5 b2 b3 b4 y : Int)
    (p1 : Partner u1 v1) (p2 : Partner u2 v2) (p3 : Partner u3 v3)
    (p4 : Partner u4 v4) (p5 : Partner u5 v5)
    (c0 : Stay (2*u1) 14 f1 f1 g g)
    (c1 : Stay (v1+u2) 11 f2 g f1 f1)
    (c2 : Stay (v2+u3) 9 f3 f1 f2 b2)
    (c3 : Stay (v3+u4) 3 f4 b2 f3 b3)
    (c4 : Stay (v4+u5) y f5 b3 f4 b4) : y = 18 := by
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := first _ _ _ _ _ _ _ p1 p2 c0 c1
  obtain ⟨rfl,rfl,rfl⟩ := next _ _ _ _ p3 c2
  obtain ⟨rfl,rfl,rfl⟩ := flank _ _ _ _ p4 c3
  unfold Partner at p5
  unfold Stay Bit at c4
  omega

/-- At V[18] the incoming low bit is zero. At W[23] it is one
    if W[22] has its required value 15. -/
theorem signal_gate (r z l a f b w c k m t : Int)
    (hr : 0 ≤ r ∧ r ≤ 15)
    (hz : (r ≤ 7 ∧ z = 1+r) ∨ (r = 8 ∧ (z = 9 ∨ z = 10)) ∨
          (9 ≤ r ∧ z = r-8))
    (ha : a = 2*(r%9)+l)
    (sw : Stay (7+z) w 0 l f b)
    (hc : Bit c)
    (hk : Bit k ∧ 0 ≤ w+1-10*k ∧ w+1-10*k ≤ 9)
    (hm : Bit m ∧ 0 ≤ w+c-10*m ∧ w+c-10*m ≤ 9)
    (ht : t = w+m-10*k) :
    (b = 1 ∧ (t = 0 ∨ t = 1)) ↔
      ((a = 3 ∨ a = 13) ∧ c = 1) ∨ a = 4 ∨ a = 5 ∨ a = 14 := by
  unfold Stay Bit at sw
  unfold Bit at hc hk hm
  have digit : (t = 0 ∨ t = 1) ↔
      w = 0 ∨ w = 1 ∨ (w = 9 ∧ c = 1) ∨ w = 10 := by
    by_cases hw : w < 9
    · have : k = 0 ∧ m = 0 := by omega
      omega
    · by_cases hw' : w = 9
      · omega
      · have : k = 1 ∧ m = 1 := by omega
        omega
  rw [digit]
  clear digit hc hk hm ht k m t
  have either : z = 1 + r%9 ∨ (r%9 = 8 ∧ z = 10) := by
    rcases hz with h | h | h
    · have : r%9 = r := Int.emod_eq_of_lt hr.1 (by omega)
      omega
    · omega
    · have : r%9 = r-9 := by
        have : r/9 = 1 := by omega
        omega
      omega
  clear hr hz
  by_cases hf : f = 0
  · omega
  · have : f = 1 ∧ b = 1 := by omega
    omega

end Continuum.Regeneration

#print axioms Continuum.Regeneration.fifth_forced
#print axioms Continuum.Regeneration.signal_gate
