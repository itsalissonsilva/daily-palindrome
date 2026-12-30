import Continuum.Settlement

namespace Continuum.MaskedScore

open RA FoldInverse WidthReturn Lean.Grind Std

abbrev Event := Nat × Nat × Nat × Nat × Nat × Nat × Nat

/-- c i is the incoming carry at column i, with c w the overflow bit. -/
def carryAt (p : List Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => (digit p i + carryAt p i) / 10

def events (n : Nat) : List Event :=
  let p := row n
  let w := p.length
  let c := carryAt p
  let g := c w
  let y := digits 10 (reverseAdd n)
  (List.range (w / 2 + 1)).map fun i =>
    let h := if g = 1 then digit y (w - i) else 0
    let s := if i < w / 2 then digit p i else
      if w % 2 = 0 then 19 else 20 + digit p i / 2
    let e := if i < w / 2 then c (w - 1 - i) else 2
    (if i = 0 then 1 else 0, g, c i, c (w - i), h, s, e)

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 2048

theorem balance :
    (events 4983 ++ events 14940 ++ events 16851 ++ events 28772).Perm
    (events 196 ++ events 13783 ++ events 19881 ++ events 107880) := by
  decide +kernel

variable {R : Type} [IntModule R]

def value (v : Event → R) (l : List Event) := l.foldr (fun e s => v e + s) 0

def H (v : Event → R) (n : Nat) := value v (events n)

private theorem app (v : Event → R) (l r : List Event) :
    value v (l ++ r) = value v l + value v r := by
  induction l with
  | nil => change value v r = 0 + value v r
           grind
  | cons e l ih =>
    change v e + value v (l ++ r) = (v e + value v l) + value v r
    rw [ih]
    grind

private theorem perm (v : Event → R) {l r : List Event} (p : l.Perm r) :
    value v l = value v r := by
  induction p with
  | nil => rfl
  | cons a _ ih =>
    change v a + _ = v a + _
    exact congrArg (v a + ·) ih
  | swap a b t =>
    change v b + (v a + value v t) = v a + (v b + value v t)
    grind
  | trans _ _ h k => exact h.trans k

theorem score_balance (v : Event → R) :
    H v 4983 + H v 14940 + H v 16851 + H v 28772 =
    H v 196 + H v 13783 + H v 19881 + H v 107880 := by
  have h := perm v balance
  simp only [app] at h
  exact h

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedAdd R]

/-- On a nonpositive successor, the present score must be no greater.
    The usual multiplier-one comparison implies this conditional one. -/
theorem obstruction (v : Event → R)
    (stop : ∀ n, 0 < n → Safe n 3 → Free (row (decimalOrbit n 3)) → H v n ≤ 0)
    (step : ∀ n, 0 < n → Safe n 4 →
      H v (reverseAdd n) ≤ 0 → H v n ≤ H v (reverseAdd n)) :
    H v 196 ≤ 0 := by
  have h := score_balance v
  have d16665 := stop 16665 (by decide) (by
    unfold Safe Free
    decide +kernel) (by
      unfold Free
      decide +kernel)
  have d28772 := stop 28772 (by decide) (by
    unfold Safe Free
    decide +kernel) (by
      unfold Free
      decide +kernel)
  have d19881 := stop 19881 (by decide) (by
    unfold Safe Free
    decide +kernel) (by
      unfold Free
      decide +kernel)
  have d196581 := stop 196581 (by decide) (by
    unfold Safe Free
    decide +kernel) (by
      unfold Free
      decide +kernel)
  have s196 : H v 887 ≤ 0 → H v 196 ≤ H v 887 := by
    have e := step 196 (by decide) (by
      unfold Safe Free
      decide +kernel)
    rw [show reverseAdd 196 = 887 by decide +kernel] at e
    exact e
  have s887 : H v 1675 ≤ 0 → H v 887 ≤ H v 1675 := by
    have e := step 887 (by decide) (by
      unfold Safe Free
      decide +kernel)
    rw [show reverseAdd 887 = 1675 by decide +kernel] at e
    exact e
  have s1675 : H v 7436 ≤ 0 → H v 1675 ≤ H v 7436 := by
    have e := step 1675 (by decide) (by
      unfold Safe Free
      decide +kernel)
    rw [show reverseAdd 1675 = 7436 by decide +kernel] at e
    exact e
  have s7436 : H v 13783 ≤ 0 → H v 7436 ≤ H v 13783 := by
    have e := step 7436 (by decide) (by
      unfold Safe Free
      decide +kernel)
    rw [show reverseAdd 7436 = 13783 by decide +kernel] at e
    exact e
  have s4983 : H v 8877 ≤ 0 → H v 4983 ≤ H v 8877 := by
    have e := step 4983 (by decide) (by
      unfold Safe Free
      decide +kernel)
    rw [show reverseAdd 4983 = 8877 by decide +kernel] at e
    exact e
  have s8877 : H v 16665 ≤ 0 → H v 8877 ≤ H v 16665 := by
    have e := step 8877 (by decide) (by
      unfold Safe Free
      decide +kernel)
    rw [show reverseAdd 8877 = 16665 by decide +kernel] at e
    exact e
  have s14940 : H v 19881 ≤ 0 → H v 14940 ≤ H v 19881 := by
    have e := step 14940 (by decide) (by
      unfold Safe Free
      decide +kernel)
    rw [show reverseAdd 14940 = 19881 by decide +kernel] at e
    exact e
  have s16851 : H v 32712 ≤ 0 → H v 16851 ≤ H v 32712 := by
    have e := step 16851 (by decide) (by
      unfold Safe Free
      decide +kernel)
    rw [show reverseAdd 16851 = 32712 by decide +kernel] at e
    exact e
  have s32712 : H v 54435 ≤ 0 → H v 32712 ≤ H v 54435 := by
    have e := step 32712 (by decide) (by
      unfold Safe Free
      decide +kernel)
    rw [show reverseAdd 32712 = 54435 by decide +kernel] at e
    exact e
  have s54435 : H v 107880 ≤ 0 → H v 54435 ≤ H v 107880 := by
    have e := step 54435 (by decide) (by
      unfold Safe Free
      decide +kernel)
    rw [show reverseAdd 54435 = 107880 by decide +kernel] at e
    exact e
  have s107880 : H v 196581 ≤ 0 → H v 107880 ≤ H v 196581 := by
    have e := step 107880 (by decide) (by
      unfold Safe Free
      decide +kernel)
    rw [show reverseAdd 107880 = 196581 by decide +kernel] at e
    exact e
  grind only

end Continuum.MaskedScore
