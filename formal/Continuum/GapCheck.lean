import Continuum.WidthClock

namespace Continuum.WidthGap

abbrev Word := List Nat

def moves : Word → Nat → Nat → Nat → List Word
  | [], _, _, _ => [[]]
  | u::w, a,b,h => [0,1].flatMap fun e =>
    let z := (u+e)%10
    if (u+e)/10 = b then
      (moves w ((u+a)/10) e (if h = 10 then 10 else z)).map
        (((u+a)%10 + if h = 10 then z else h) :: ·)
    else []

def go (g : Nat) (w : Word) := moves w 0 g (if g = 0 then 10 else 1)

def reach (ok : Word → Bool) : Nat → Nat → Word → Bool
  | 0, r, w => r == 0 && ok w
  | k+1, r, w =>
    (r == 0 && ok w) ||
    (go 0 w).any (reach ok k r) ||
    (r == 1 && (go 1 w).any (reach ok k 0))

def small (w : Word) := w.all (· < 10)

def chain : Nat → Word → Bool
  | 0, w => small w
  | d+1, w => small w && reach (chain d) 6 1 (w.map (2*·))

def roots : Nat → List Word
  | 0 => [[]]
  | k+1 => (roots k).flatMap fun w =>
    ((List.range 10).map fun u => w ++ [u]).filter fun v =>
      (k != 0 || v != [0]) && chain 6 v

-- See CheckWidthGap.lean for an executable check outside the normal build.

end Continuum.WidthGap
