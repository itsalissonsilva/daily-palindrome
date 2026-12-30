import Continuum.Columns

namespace Continuum
open RA

def observation (n : Nat) (k : Nat := 4) :=
  let ds := digits 10 n
  (ds.length, ds.reverse.take k, ds.take k, n % 99)

def history4 (n : Nat) := (observation n 4, observation (reverseAdd n) 4)

theorem decimal_window_obstruction :
    let x := decimalOrbit 196 23
    let z := 900502875998
    history4 x = history4 z ∧
    ¬ IsPalindrome 10 (reverseAdd (reverseAdd x)) ∧
    IsPalindrome 10 (reverseAdd (reverseAdd z)) := by
  have hx : decimalOrbit 196 23 = 900544455998 := by decide +kernel
  rw [hx]
  dsimp only
  unfold IsPalindrome
  decide +kernel

theorem no_window_rule (safe : (Nat × List Nat × List Nat × Nat) ×
    (Nat × List Nat × List Nat × Nat) → Prop)
    (covers : ∀ t, safe (history4 (decimalOrbit 196 t)))
    (sound : ∀ n, safe (history4 n) → ¬ IsPalindrome 10 (reverseAdd (reverseAdd n))) :
    False := by
  obtain ⟨he, _, hp⟩ := decimal_window_obstruction
  refine sound 900502875998 ?_ hp
  rw [← he]
  exact covers 23

end Continuum
