import Std

namespace Residual

/- A finite observation budget for products of sections and stored tags.
   Delta = b - a corresponds to alpha = a / b. -/
theorem stable {G D : Type} (L : G → Nat) (mul : G → G → G)
    (sec : G → D → G) (a b C B R : Nat) (hb : 0 < b)
    (prod : ∀ x y, L (mul x y) ≤ L x + L y)
    (contract : ∀ x d, b * L (sec x d) ≤ a * L x + C)
    (room : a * B + C + b * R ≤ b * B)
    (g h : G) (d : D) (hg : L g ≤ B) (hh : L h ≤ R) :
    L (mul (sec g d) h) ≤ B := by
  have h₁ := Nat.mul_le_mul_left b (prod (sec g d) h)
  rw [Nat.mul_add] at h₁
  have h₂ := contract g d
  have h₃ := Nat.mul_le_mul_left a hg
  have h₄ := Nat.mul_le_mul_left b hh
  have h₅ : b * L (mul (sec g d) h) ≤ b * B := by omega
  exact Nat.le_of_mul_le_mul_left h₅ hb

def carryOut (x d : Int) : Int := (x + d) / 2

theorem digitBound (x d r : Int) (hd : 0 ≤ d ∧ d ≤ 1)
    (hx : -r ≤ x ∧ x ≤ r) :
    -(r + 1) ≤ 2 * carryOut x d ∧ 2 * carryOut x d ≤ r + 1 := by
  unfold carryOut
  omega

def round (x d : Int) : Int := 2 + carryOut x d

theorem closedFour (x d : Int) (hd : 0 ≤ d ∧ d ≤ 1)
    (hx : 0 ≤ x ∧ x ≤ 4) :
    0 ≤ round x d ∧ round x d ≤ 4 := by
  unfold round carryOut
  omega

theorem attainedFour : round (round (round 0 1) 1) 1 = 4 := by decide

/- Successor and predecessor in signed binary. -/
def act (pos : Bool) : List Bool → List Bool
  | [] => []
  | d :: w => (!d) :: (if d == pos then act (!pos) w else w)

theorem inverse (p : Bool) (w : List Bool) :
    act (!p) (act p w) = w := by
  induction w generalizing p with
  | nil => rfl
  | cons d w ih =>
    have plusMinus : act true (act false w) = w := ih false
    have minusPlus : act false (act true w) = w := ih true
    cases p <;> cases d <;> simp [act, plusMinus, minusPlus]

def step (u w : List Bool) := u ++ act true w.tail

theorem minus (w : List Bool) :
    step [] (step [false] (step [false] (step [false,true] (false :: w)))) =
    false :: act false w := by
  have h : act false (act true w) = w := inverse true w
  simp [step, act, h]

theorem insert (w : List Bool) :
    step [false] (step [false,true] (false :: w)) = false :: false :: w := by
  have h : act false (act true w) = w := inverse true w
  simp [step, act, h]

theorem remove (w : List Bool) :
    step [] (step [false,true] (step [] (false :: false :: w))) =
    false :: w := by
  have h : act false (act true w) = w := inverse true w
  simp [step, act, h]

theorem same (w : List Bool) :
    step [] (step [false,true] (false :: w)) = false :: w := by
  have h : act false (act true w) = w := inverse true w
  simp [step, act, h]

end Residual
