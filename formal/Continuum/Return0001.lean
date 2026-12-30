import Std

/- The head of the symmetric middle at phases D,A,B,C.
   The two free bits in s are the reverse inputs from the next position. -/
namespace Continuum.Return0001

abbrev Bits := Fin 4

def start (i : Bits) : Nat := if i.val == 3 then 9 else 4 + i.val

def edge (x y : Nat) : Bool :=
  (x == 6 && (y == 4 || y == 5 || y == 6 || y == 9)) ||
  (x == 4 && (y == 5 || y == 6)) ||
  ((x == 5 || x == 9) && y == 6)

/-- The output sum, reverse growth bit and reverse stay bit. -/
def pair (p f x : Nat) (s : Bits) : Nat × Nat × Nat :=
  let r := (x + s.val/2)/10
  let q := (p+r)%10 + (x+f)%10
  (q%10 + (q+s.val%2)%10, r, (q+s.val%2)/10)

def test (i d a b c : Bits) : Bool :=
  let x := start i
  let w := pair 9 1 x d
  let u := pair 12 1 w.1 a
  let v := pair 11 1 u.1 b
  let y := pair 7 0 v.1 c
  -- At D a low growth bit implies a high stay bit by the run of 9s.
  let possible := w.2.1 != 0 || w.2.2 == 1
  !(possible && edge x y.1) ||
    (w.2.1 == 0 && w.2.2 == 1 && u.2.2 == 0 && v.2.2 == 0 && y.2.2 == 1)

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem observation_suffices : ∀ (i d a b c : Bits), test i d a b c = true := by
  decide +kernel

end Continuum.Return0001

#print axioms Continuum.Return0001.observation_suffices
