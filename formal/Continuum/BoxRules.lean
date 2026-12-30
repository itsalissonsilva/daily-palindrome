import Continuum.WindowSound

namespace Continuum.BoxRules
abbrev Box := Nat × Nat
def plus (x z : Box) : Box := (x.1+z.1,x.2+z.2)
def carry (s : Box) : Box := (s.1/10,s.2/10)
def out (s : Box) : Box :=
  if s.1/10 = s.2/10 then (s.1%10,s.2%10) else (0,9)

/-- A single common width is required at the final carry only. -/
def settled : List Box → Box → Bool
  | [], c => decide (c.1 = c.2)
  | x::xs, c => settled xs (carry (plus x c))

def emit : List Box → Box → List Box
  | [], c => if c.1 = 0 then [] else [c]
  | x::xs, c => out (plus x c) :: emit xs (carry (plus x c))

def fold (y : List Box) := List.zipWith plus y y.reverse
def next (xs : List Box) := fold (emit xs (0,0))

def fee (x : Box) :=
  let q := max x.1 (min x.2 4)
  q*q+20-9*q

def floorCredit : List Box → Nat
  | [] => 0
  | x::xs => fee x + floorCredit xs

def paid (xs : List Box) := decide (20*xs.length < floorCredit xs)

def pass : Nat → List Box → Bool
  | 0, xs => paid xs
  | d+1, xs => paid xs && settled xs (0,0) && pass d (next xs)

def mask (retain : Nat → Bool) : Nat → List Nat → List Box
  | _, [] => []
  | i, p::ps => (if retain i then (p,p) else (0,18)) :: mask retain (i+1) ps

def keep (i : Nat) : Bool := decide (i < 208 ∨ 626 ≤ i ∨ (250 ≤ i ∧ i < 584))
def initial := mask keep 0 (FoldInverse.row WindowCheck.refSeed)

end Continuum.BoxRules
