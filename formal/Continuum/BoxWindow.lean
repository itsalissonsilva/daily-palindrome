import Continuum.BoxCheck
import Continuum.ManyBands
import Continuum.SharedTail

namespace Continuum
open RA FoldInverse EnergySearch BoxRules Bands

/-- The same step-2000 observation protects every compatible completion
    through offset 115, including the previously unpaid offset 73. -/
theorem decimal_box_window (m : Nat) (pos : 0 < m)
    (h : Agree (row (decimalOrbit 196 2000)) (row m) 208 250) :
    (∀ k ≤ 115, 9*mirrorMass (decimalOrbit m k) < mirrorEnergy (decimalOrbit m k)) ∧
    (∀ k, 0 < k → k ≤ 115 → ¬ IsPalindrome 10 (decimalOrbit m k)) := by
  have safe := decimal_box_pass pos (starts pos h) all115
  refine ⟨safe,?_⟩
  rintro (_|k) pos' le hit
  · omega
  have a := safe k (by omega)
  have b := safe (k+1) le
  rw [decimalOrbit] at hit b
  rcases decimal_energy_dichotomy _ (span m k pos).1 hit with u|u <;> omega

theorem decimal_box_base :
    (∀ t, 261 ≤ t → t ≤ 2115 →
      9*mirrorMass (decimalOrbit 196 t) < mirrorEnergy (decimalOrbit 196 t)) ∧
    (∀ t, 0 < t → t ≤ 2115 → ¬ IsPalindrome 10 (decimalOrbit 196 t)) := by
  have h := decimal_box_window _ (span 196 2000 (by decide)).1 ⟨rfl,fun _ _ _ => rfl⟩
  constructor
  · intro t lo hi
    by_cases small : t < 2025
    · exact decimal_extended_base.1 t lo small
    have a := h.1 (t-2000) (by omega)
    rw [shift,show 2000+(t-2000) = t by omega] at a
    exact a
  · intro t lo hi
    by_cases small : t < 2025
    · exact decimal_extended_base.2 t lo small
    have a := h.2 (t-2000) (by omega) (by omega)
    rw [shift,show 2000+(t-2000) = t by omega] at a
    exact a

end Continuum
