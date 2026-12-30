import Continuum.CreditSearch

namespace Continuum
open RA EnergySearch EnergyBarrier CreditSearch

/-- Constraints on any first loss. Every actual earlier exterior must survive
    backward pruning at exactly the remaining time, at every legal resolution. -/
structure EnergyLoss (t : Nat) : Prop where
  late : 261 ≤ t
  low : mirrorEnergy (decimalOrbit 196 t) ≤ 9 * mirrorMass (decimalOrbit 196 t)
  early : ∀ j, 261 ≤ j → j < t →
    9 * mirrorMass (decimalOrbit 196 j) < mirrorEnergy (decimalOrbit 196 j)
  age : 2 * width (decimalOrbit 196 t) + 29 ≤ t ∧ t + 199 ≤ 4 * width (decimalOrbit 196 t)
  phase : decimalOrbit 196 t % 9 = 196 * 2^t % 9 ∧ decimalOrbit 196 t % 11 = 0
  budget : ∀ k, k+k ≤ width (decimalOrbit 196 t) →
    credit ((pairs (digits 10 (decimalOrbit 196 t))).take k) ≤ 10 * width (decimalOrbit 196 t)
  survives : ∀ j, j ≤ t → ∀ w cap, matchesRow (decimalOrbit 196 j) w cap →
    ¬ Excludes w cap (t-j)

theorem decimal_first_energy_loss (t : Nat) (ht : 261 ≤ t)
    (low : mirrorEnergy (decimalOrbit 196 t) ≤ 9 * mirrorMass (decimalOrbit 196 t))
    (prior : ∀ j, 261 ≤ j → j < t →
      9 * mirrorMass (decimalOrbit 196 j) < mirrorEnergy (decimalOrbit 196 j)) :
    EnergyLoss t := by
  have phase := decimal_orbit_residues t
  refine ⟨ht, low, prior, decimal_energy_age _ ht, ⟨phase.1, phase.2 (by omega)⟩, ?_, ?_⟩
  · intro k hk
    have pos : 0 < decimalOrbit 196 t := (EnergySearch.span 196 t (by decide)).1
    obtain ⟨_,_,sym,_⟩ := real_run _ pos
    unfold width at hk ⊢
    have b := outside _ ((symmetric_iff _).mpr sym) k (by simpa)
    have e := identity (pairs (digits 10 (decimalOrbit 196 t)))
    rw [pairs_length] at e
    unfold mirrorEnergy mirrorMass at low
    omega
  · intro j hj w cap known rejected
    have e := sound rejected known
    rw [shift, show j+(t-j) = t by omega] at e
    omega

/-- If the constrained backward search is empty at every time, the gap persists. -/
theorem decimal_energy_no_loss (empty : ∀ t, ¬ EnergyLoss t) :
    ∀ t, 261 ≤ t → 9 * mirrorMass (decimalOrbit 196 t) < mirrorEnergy (decimalOrbit 196 t) := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro ht
    apply Nat.lt_of_not_ge
    intro low
    exact empty t (decimal_first_energy_loss t ht low (fun j start h => ih j h start))

end Continuum
