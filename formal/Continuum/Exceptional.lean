import Std

/- Local statements used in EXCEPTIONAL_DYNAMICS.md. Positions in the
   last two lemmas are relative to the right end of the growing prefix. -/
namespace Continuum.Exceptional

def Bit (x : Int) := 0 ≤ x ∧ x ≤ 1
def Emit (x i c : Int) := Bit i ∧ Bit c ∧ 0 ≤ x+i-10*c ∧ x+i-10*c ≤ 9

theorem birth (x a b f h : Int)
    (lo : Emit x a f) (hi : Emit x b h) :
    2*x+a+b-10*(f+h) = 9 ↔ a ≠ b ∧ x%5 = 4 := by
  unfold Emit Bit at lo hi
  omega

theorem ordinary (a b c i j f h : Int)
    (l : Emit (a+b) i f) (r : Emit (b+c) j h)
    (u : a+b ≠ 9) (v : b+c ≠ 9) :
    f-h = (if a+b ≥ 10 then 1 else 0) - (if b+c ≥ 10 then 1 else 0) := by
  unfold Emit Bit at l r
  by_cases m : a+b ≥ 10 <;> by_cases n : b+c ≥ 10 <;> simp [m,n] <;> omega

/-- X is the terminal sum, i the forward bit just before its exposed join.
    U is the preceding growth code. The next two symbols before the
    second growth have raw values Y and Z. -/
def First (X i U l Y Z : Int) :=
  0 ≤ X ∧ X ≤ 8 ∧ Bit i ∧ -1 ≤ U ∧ U ≤ 10 ∧ Bit l ∧
  (U = 10 → l = 0) ∧ Z = 2*X+i ∧ Y = 2*(U+X)+l+1-20*i

theorem one (X i U l Y Z : Int) (a : First X i U l Y Z)
    (z : Z = 0 ∨ Z = 9) (pass : Z = 9 → 10 ≤ Y)
    (y : Y = 1 ∨ Y = 3 ∨ Y = 10 ∨ Y = 12) :
    X = 0 ∧ i = 0 ∧ Z = 0 := by
  unfold First Bit at a
  omega

theorem three (X i U l Y Z : Int) (a : First X i U l Y Z)
    (z : Z = 1 ∨ Z = 10)
    (y : Y = 4 ∨ Y = 6 ∨ Y = 13 ∨ Y = 15) :
    X = 5 ∧ i = 0 ∧ Z = 10 ∧ (Y = 13 ∨ Y = 15) ∧ (U = 1 ∨ U = 2) := by
  unfold First Bit at a
  omega


/-- The two even phases use the same bounds with d = 0 or 1. -/
theorem even_ports (X i U l Y Z d : Int)
    (a : First X i U l Y Z) (nonneg : U ≥ 0) (hd : Bit d)
    (z : Z = 6 ∨ Z = 15) (y : Y = 4+2*d ∨ Y = 13+2*d) :
    (X = 3 ∧ l = 0 ∧ U = 3+d) ∨ (X = 7 ∧ U = 9+d-5*l) := by
  unfold First Bit at *
  omega

/-- A 5-cell island with two opposite-sign neighbours.
    All entries in the eight frames are resets in the isolated cell
    calculations. Codes are therefore just reduction on the two branches. -/
def code (x : Nat) : Nat := if x ≥ 10 then x-9 else x
def joins (p : List Nat) : List Nat :=
  p.zipWith (fun x y => code x + code y) p.tail
def endSum (x : Nat) := if x ≥ 10 then x-10 else x+10
def opposite (x : Nat) := 18-x
def norm (x a : Nat) := (x + (if a ≥ 10 then 1 else 0)) % 10
def stay (p : List Nat) : List Nat :=
  let left := opposite (p.headD 9) :: p
  let right := p.tail ++ [opposite (p.getLast?.getD 9)]
  (p.zipWith norm left).zipWith (· + ·) (p.zipWith norm right)
def valid (p : List Nat) : Bool :=
  p == p.reverse && p.all fun x => x ≤ 18 && x != 9
def frame (c next : List Nat) : Bool :=
  let a := endSum (c.headD 9)
  let q := [a] ++ joins c ++ [a]
  let b := stay q
  let z := joins b
  valid c && valid q && valid b && valid z && stay z == next

def centers : List (List Nat) :=
  let a := [[11,14,12,14,11], [18,5,10,5,18], [15,5,18,5,15], [13,8,4,8,13]]
  a ++ a.map (List.map opposite)

set_option maxRecDepth 4000
set_option maxHeartbeats 800000
theorem center_cycle :
    (centers.zipWith frame (centers.tail ++ centers.take 1)).all id = true := by
  decide

end Continuum.Exceptional
#print axioms Continuum.Exceptional.even_ports
#print axioms Continuum.Exceptional.center_cycle
#print axioms Continuum.Exceptional.birth
#print axioms Continuum.Exceptional.ordinary
#print axioms Continuum.Exceptional.one
#print axioms Continuum.Exceptional.three
