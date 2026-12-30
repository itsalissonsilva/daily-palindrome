import Continuum.Common

namespace Continuum

/-- Reading the units digit first as the new leading digit drops reversed zeros. -/
def decimalReverse (n : Nat) : Nat :=
  (digits 10 n).foldl (fun acc d => 10 * acc + d) 0

def reverseAdd (n : Nat) : Nat := n + decimalReverse n

def decimalOrbit (seed : Nat) : Nat → Nat
  | 0 => seed
  | t + 1 => reverseAdd (decimalOrbit seed t)

def PositiveHit (seed bound : Nat) : Prop :=
  ∃ t, 0 < t ∧ t ≤ bound ∧ IsPalindrome 10 (decimalOrbit seed t)

private def hitsWithin (seed bound : Nat) : Bool :=
  (List.range bound).any fun i =>
    let ds := digits 10 (decimalOrbit seed (i + 1))
    ds == ds.reverse

private theorem hitsWithin_iff (seed bound : Nat) :
    hitsWithin seed bound = true ↔ PositiveHit seed bound := by
  simp only [hitsWithin, List.any_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨i, hi, h⟩
    exact ⟨i + 1, by omega, by omega, h⟩
  · rintro ⟨_ | i, ht, hbound, h⟩
    · omega
    · exact ⟨i, by omega, h⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checkedSeeds :
    (List.range 195).all (fun i => hitsWithin (i + 1) 24) = true := by
  decide +kernel

/-- The uniform positive-time bound below 196 is sharp, witnessed by 89. -/
theorem decimal_hits_below_196 :
    (∀ n : Nat, 0 < n → n < 196 → PositiveHit n 24) ∧
    ¬ PositiveHit 89 23 ∧
    decimalOrbit 89 24 = 8813200023188 ∧
    IsPalindrome 10 (decimalOrbit 89 24) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (_ | i) hn hlt
    · omega
    exact (hitsWithin_iff _ _).mp
      (List.all_eq_true.mp checkedSeeds i (List.mem_range.mpr (by omega)))
  · rw [← hitsWithin_iff]
    decide +kernel
  · decide +kernel
  · unfold IsPalindrome
    decide +kernel

end Continuum
