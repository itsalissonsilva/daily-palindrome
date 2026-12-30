import Std

/- Arithmetic at a symmetric odd center after a growth and a stay. -/
namespace Continuum.Absorption

def Bit (i : Int) : Prop := 0 ≤ i ∧ i ≤ 1
def Emits (q a i : Int) : Prop := Bit a ∧ Bit i ∧ 0 ≤ q+a-10*i ∧ q+a-10*i ≤ 9
def Pair (u v : Int) : Prop :=
  (0 ≤ u ∧ u ≤ 9 ∧ v = u) ∨ (u = -1 ∧ v = 10) ∨ (u = 10 ∧ v = -1)

/-- Both last joins come from one even symmetric row.
    c is the ordinary code at the two equal central positions. -/
def Source (l m r w u v c : Int) : Prop :=
  -1 ≤ w ∧ w ≤ 10 ∧ Pair u v ∧ 0 ≤ c ∧ c ≤ 9 ∧
  l = w+v ∧ m = u+c ∧ r = 2*c

/-- The outermost sum of the five is a reset in each application. -/
def Stay (l m r a i j k h x y z : Int) : Prop :=
  Emits l a i ∧ Emits l h i ∧ Emits m i j ∧ Emits m k h ∧ Emits r j k ∧
  x = 2*l+a+h-20*i ∧ y = 2*m+i+k-10*(j+h) ∧ z = 2*r+2*j-20*k

theorem close (l m r a i j k h : Int)
    (s : Stay l m r a i j k h 5 10 14) (even : r%2 = 0)
    (join : 2*m ≤ 20+r) :
    l = 12 ∧ m = 14 ∧ r = 16 ∧ a = 0 ∧ i = 1 := by
  unfold Stay Emits Bit at s
  have hk : k = 0 ∨ k = 1 := by omega
  rcases hk with hk | hk <;> omega

theorem close_codes (l m r w u v c : Int)
    (s : Source l m r w u v c) (x : l = 12 ∧ m = 14 ∧ r = 16) :
    w = 6 ∧ u = 6 ∧ v = 6 ∧ c = 8 := by
  unfold Source Pair at s
  omega

theorem closing_seam (q d e : Int)
    (bound : q ≥ 5) (lo : Emits q d 0) (hi : Emits q 1 e)
    (out : 2*q+d+1-10*e = 9) : q = 9 ∧ d = 0 ∧ e = 1 := by
  unfold Emits Bit at *
  omega

/-- The outer low sum x, the adjacent codes u,v and the central code c.
    The two first-stay joins m,r are resets with bits j,k. -/
theorem centers (x u v c m r j k : Int)
    (low : 0 ≤ x ∧ x ≤ 8) (h : Pair u v) (hv : v ≥ 0)
    (hc : 0 ≤ c ∧ c ≤ 9)
    (joins : m = x+v ∧ r = u+c)
    (bits : Bit j ∧ Bit k)
    (b0 : 2*x+j = 6 ∨ 2*x+j = 15)
    (b1 : 2*m+1+k-20*j = 6 ∨ 2*m+1+k-20*j = 15)
    (b2 : 2*r+j+k-20*k = 8 ∨ 2*r+j+k-20*k = 17) :
    (x = 3 ∧ v = 4 ∧ c = 0) ∨
    (x = 7 ∧ v = 5 ∧ c = 8) ∨
    (x = 7 ∧ v = 10 ∧ c = 9) := by
  unfold Bit at bits
  unfold Pair at h
  by_cases x3 : x = 3
  · left
    omega
  right
  by_cases k0 : k = 0
  · right
    omega
  left
  omega

theorem ordinary_parent (l m r a i j k h w u v c y : Int)
    (s : Stay l m r a i j k h 7 y 8)
    (p : Source l m r w u v c) (hy : y = 5 ∨ y = 14) :
    l = 13 ∧ m = 6 ∧ r = 14 ∧ a = 1 ∧ i = 1 ∧ w = 3 ∧ u = -1 ∧ y = 14 := by
  unfold Stay Emits Bit at s
  unfold Source Pair at p
  have hk : k = 0 ∨ k = 1 := by omega
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hk with hk | hk <;> rcases hi with hi | hi <;> omega

theorem forced_parent (l m r a i j k h w u v c : Int)
    (s : Stay l m r a i j k h 7 9 18)
    (p : Source l m r w u v c) :
    l = 13 ∧ m = 9 ∧ r = 8 ∧ a = 1 ∧ i = 1 ∧ w = 8 ∧ u = 5 ∧ c = 4 := by
  unfold Stay Emits Bit at s
  unfold Source Pair at p
  have hk : k = 0 ∨ k = 1 := by omega
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hk with hk | hk <;> rcases hi with hi | hi <;> omega

theorem birth (q d e : Int)
    (lo : Emits q d 1) (hi : Emits q 1 e)
    (out : 2*q+d+1-10*(1+e) = 9) : q = 14 ∧ d = 0 := by
  unfold Emits Bit at *
  omega

/-- A half of the first stay. Opposite sides may have distinct bits k and t. -/
def Half (x u v c m r j k t : Int) : Prop :=
  0 ≤ x ∧ x ≤ 8 ∧ Pair u v ∧ v ≥ 0 ∧ -1 ≤ c ∧ c ≤ 10 ∧
  m = x+v ∧ r = u+c ∧ Bit j ∧ Bit k ∧ Bit t ∧
  (2*x+j = 6 ∨ 2*x+j = 15) ∧
  (2*m+1+k-20*j = 6 ∨ 2*m+1+k-20*j = 15) ∧
  (2*r+j+t-20*k = 8 ∨ 2*r+j+t-20*k = 17)

theorem lock (x u v c m r j k t : Int)
    (s : Half x u v c m r j k t) : k ≤ t := by
  unfold Half Pair Bit at s
  omega

/-- When the preceding seam transmits, the bit coming from outside is 1-i.
    h travels out of m and j travels in toward the central join. -/
def Flank (l m i j k h y : Int) : Prop :=
  Emits l (1-i) i ∧ Emits l h i ∧ Emits m i j ∧ Emits m k h ∧
  7 = 2*l+1-i+h-20*i ∧ y = 2*m+i+k-10*(j+h)

theorem nine_flank (l m i j k h : Int)
    (p : Flank l m i j k h 9) : j+k = 1 := by
  unfold Flank Emits Bit at p
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with hi | hi <;> omega

theorem eighteen (r j k : Int)
    (e : Emits r j k) (out : 18 = 2*r+2*j-20*k)
    (opp : j+k = 1) (bound : r ≤ 18) : r = 8 ∧ j = 1 ∧ k = 0 := by
  unfold Emits Bit at e
  omega

def Side (l m w u v s t : Int) : Prop :=
  -1 ≤ w ∧ w ≤ 10 ∧ Pair u v ∧ Pair s t ∧ l = w+v ∧ m = u+t

def Bound (s j k : Int) : Prop :=
  s ≤ 10 ∧ ((k = 0 ∧ 2*s > 4-j) ∨
  (k = 1 ∧ ((j = 0 ∧ (s ≤ 3 ∨ s = 10)) ∨ (j = 1 ∧ (s = -1 ∨ s ≥ 7)))))

theorem side_bound (l m i j k h y w u v s t : Int)
    (p : Flank l m i j k h y) (hy : y = 5 ∨ y = 14)
    (q : Side l m w u v s t) :
    Bound s j k := by
  unfold Bound
  unfold Flank Emits Bit at p
  unfold Side Pair at q
  have hi : i = 0 ∨ i = 1 := by omega
  have hk : k = 0 ∨ k = 1 := by omega
  rcases hi with hi | hi <;> rcases hk with hk | hk <;> omega

theorem no_eight (s t j k : Int)
    (p : Bound s j k)
    (q : Bound t j k)
    (out : 8 = 2*(s+t)+2*j-20*k) : False := by
  unfold Bound at *
  omega

theorem driver (l m i h w u v s t : Int)
    (p : Flank l m i 1 0 h 9) (q : Side l m w u v s t) :
    (s = -1 ∧ u = 4 ∧ w = 9) ∨ (5 ≤ s ∧ s ≤ 9 ∧ (s = 9 → u = 5 ∧ w = 8)) := by
  unfold Flank Emits Bit at p
  unfold Side Pair at q
  omega

/-- Two adjacent resets in B, then a 9 with opposite bits and an 18.
    The 9 is on the left of the central join, up to reflection. -/
def OpenEnd (x q i : Int) : Prop :=
  (0 ≤ x ∧ x ≤ 8 ∧ q = 10+x ∧ i = 1) ∨
  (10 ≤ x ∧ x ≤ 18 ∧ q = x-10 ∧ i = 0)

theorem left_end (x q i a m j b v : Int)
    (o : OpenEnd x q i) (e : Emits q a i) (f : Emits m i j) (g : Emits m b a)
    (first : 2*q+1-i+a-20*i = 9 ∨ 2*q+1-i+a-20*i = 18)
    (second : 2*m+i+b-10*(j+a) = 4)
    (join : m = x-9*(1-i)+v) (range : -1 ≤ v ∧ v ≤ 10) :
    j = 1 ∧ ((b = 1 ∧ v = 7) ∨ (b = 0 ∧ v = 3)) := by
  unfold OpenEnd at o
  unfold Emits Bit at *
  rcases o with o | o <;> omega

theorem middle (b u n j k r h d v w x y : Int)
    (left : (b = 1 ∧ u = 7) ∨ (b = 0 ∧ u = 3))
    (e : Emits n 1 j) (f : Emits n k b)
    (g : Emits r j h) (a : Emits r d k)
    (third : 2*n+1+k-10*(j+b) = 9)
    (fourth : 2*r+j+d-10*(h+k) = 18)
    (p : Pair v w) (q : Pair x y)
    (join : n = u+w ∧ r = v+y) :
    h = 0 ∧ ((d = 1 ∧ (x = 1 ∨ x = 2)) ∨ (d = 0 ∧ x = 8)) := by
  unfold Emits Bit Pair at *
  have hj : j = 0 ∨ j = 1 := by omega
  rcases left with l | l <;> rcases hj with hj | hj <;> omega

theorem right_end (d u m i h x : Int)
    (mid : (d = 1 ∧ (u = 1 ∨ u = 2)) ∨ (d = 0 ∧ u = 8))
    (e : Emits m 0 i) (f : Emits m h d)
    (fifth : 2*m+h-10*(i+d) = 5 ∨ 2*m+h-10*(i+d) = 14)
    (range : 0 ≤ x ∧ x ≤ 9) (join : m = u+x) : False := by
  unfold Emits Bit at *
  rcases mid with l | l <;> omega

theorem right_join (x j k v m b : Int)
    (edge : 0 ≤ x ∧ x ≤ 8)
    (endval : 2*x+j = 5 ∨ 2*x+j = 14)
    (inner : b = 2*m+1+k-20*j ∧ (b = 8 ∨ b = 17))
    (join : m = x+v ∧ -1 ≤ v ∧ v ≤ 10)
    (f : Emits m 1 j) (g : Emits m k j) :
    x = 7 ∧ j = 0 ∧ k = 0 ∧ m = 8 ∧ v = 1 := by
  unfold Emits Bit at *
  omega

theorem left_join (x a b c m n j k l u v r s : Int)
    (edge : 0 ≤ x ∧ x ≤ 8)
    (first : a = 2*x+j ∧ (a = 0 ∨ (a = 9 ∧ b = 12)))
    (second : b = 2*m+1+k-20*j ∧ (b = 3 ∨ b = 12))
    (third : c = 2*n+j+l-10*(r+k) ∧ (c = 4 ∨ c = 13))
    (p : Pair u v) (joins : m = x+v ∧ n = u+s ∧ -1 ≤ s ∧ s ≤ 10)
    (f : Emits m 1 j) (g : Emits m k j) (e : Emits n j r) (h : Emits n l k)
    (h0 : l = 0) :
    x = 0 ∧ j = 0 ∧ ((n = 2 ∧ r = 0 ∧ s = 1 ∧ m = 1) ∨
      (n = 12 ∧ r = 1 ∧ s = 7 ∧ m = 5)) := by
  unfold Pair at p
  unfold Emits Bit at *
  have hj : j = 0 ∨ j = 1 := by omega
  have hk : k = 0 ∨ k = 1 := by omega
  rcases hj with hj | hj <;> rcases hk with hk | hk <;> omega

theorem meet (n r s m q : Int)
    (side : (n = 2 ∧ r = 0 ∧ s = 1 ∧ m = 1) ∨
      (n = 12 ∧ r = 1 ∧ s = 7 ∧ m = 5))
    (join : q = s+1)
    (fourth : 2*q+r = 4 ∨ 2*q+r = 13) :
    n = 2 ∧ r = 0 ∧ s = 1 ∧ m = 1 ∧ q = 2 := by
  omega

theorem back_zero (l a h i b : Int)
    (nonneg : 0 ≤ l) (f : Emits l a i) (g : Emits l h b)
    (cut : a+b = 1) (out : 2*l+a+h-10*(i+b) = 0) :
    l = 10 ∧ i = 1 ∧ h = 0 := by
  unfold Emits Bit at *
  have hb : b = 0 ∨ b = 1 := by omega
  rcases hb with hb | hb <;> omega

theorem back_left (m j k u v s t y : Int)
    (p : Pair u v) (q : Pair s t)
    (joins : 10 = 6+v ∧ m = u+t)
    (f : Emits m 1 j) (g : Emits m k 0)
    (out : y = 2*m+1+k-10*j) (hy : y = 1 ∨ y = 10) :
    m = 4 ∧ j = 0 ∧ k = 1 ∧ s = 0 := by
  unfold Pair Emits Bit at *
  omega

theorem back_middle (s t r j k y : Int)
    (p : Pair s t) (join : r = 0+s)
    (f : Emits r 0 k) (g : Emits r j 1)
    (out : y = 2*r+j-10*(k+1)) (hy : y = 1 ∨ y = 10) :
    r = 10 ∧ t = -1 ∧ k = 1 ∧ j = 1 := by
  unfold Pair Emits Bit at *
  omega

theorem back_right (l m i h y u : Int) (p : Flank l m i 1 1 h y)
    (hy : y = 1 ∨ y = 10) (q : m = u-1) (bound : u ≤ 10) : False := by
  unfold Flank Emits Bit at p
  omega

theorem standard_half (x j k t m n u v s : Int)
    (low : 0 ≤ x ∧ x ≤ 8) (bits : Bit j ∧ Bit k ∧ Bit t)
    (pair : Pair u v) (joins : m = x+v ∧ n = u+s ∧ -1 ≤ s ∧ s ≤ 10)
    (ab : (2*x+j = 0 ∧ (2*m+1+k-20*j = 1 ∨ 2*m+1+k-20*j = 10)) ∨
          (2*x+j = 9 ∧ 2*m+1+k-20*j = 10))
    (c : 2*n+j+t-20*k = 5 ∨ 2*n+j+t-20*k = 14) :
    x = 0 ∧ k ≤ t ∧ (k = t → ((u = 0 ∧ s = 7) ∨ (u = 4 ∧ s = 8))) := by
  unfold Bit at bits
  unfold Pair at pair
  have hk : k = 0 ∨ k = 1 := by omega
  rcases hk with hk | hk <;> omega

theorem standard_left (m j k s t y : Int)
    (p : Pair s t) (join : m = 4+t)
    (f : Emits m 1 j) (g : Emits m k 0)
    (out : y = 2*m+1+k-10*j) (hy : y = 0 ∨ y = 4 ∨ y = 13) :
    m = 6 ∧ j = 0 ∧ k = 0 ∧ s = 2 ∧ y = 13 := by
  unfold Pair Emits Bit at *
  omega

end Continuum.Absorption
#print axioms Continuum.Absorption.standard_half
#print axioms Continuum.Absorption.standard_left
#print axioms Continuum.Absorption.back_zero
#print axioms Continuum.Absorption.back_left
#print axioms Continuum.Absorption.back_middle
#print axioms Continuum.Absorption.back_right
#print axioms Continuum.Absorption.right_join
#print axioms Continuum.Absorption.left_join
#print axioms Continuum.Absorption.meet
#print axioms Continuum.Absorption.lock
#print axioms Continuum.Absorption.nine_flank
#print axioms Continuum.Absorption.eighteen
#print axioms Continuum.Absorption.side_bound
#print axioms Continuum.Absorption.no_eight
#print axioms Continuum.Absorption.driver
#print axioms Continuum.Absorption.left_end
#print axioms Continuum.Absorption.middle
#print axioms Continuum.Absorption.right_end
#print axioms Continuum.Absorption.close
#print axioms Continuum.Absorption.close_codes
#print axioms Continuum.Absorption.closing_seam
#print axioms Continuum.Absorption.centers
#print axioms Continuum.Absorption.ordinary_parent
#print axioms Continuum.Absorption.forced_parent
#print axioms Continuum.Absorption.birth
