import Continuum.Windows
import Continuum.EnergyBase

namespace Continuum
open EnergySearch EnergyBarrier Inherit Rooted SplitBound Residual RA

/-- The finite base is taken from checked blocks, with no probe-count
    assumption. A one-sided credit above 10W suffices after the cutoff. -/
theorem decimal_single_credit_tail
    (funded : ∀ t, 2000 ≤ t →
      10*(replay (t-261)).length < credit (portion (replay (t-261)))) :
    (∀ t, 261 ≤ t → 9*mirrorMass (state t) < mirrorEnergy (state t)) ∧
    (∀ t, 0 < t → ¬ IsPalindrome 10 (state t)) := by
  have tail (t : Nat) (ht : 261 ≤ t) :
      9*mirrorMass (state t) < mirrorEnergy (state t) := by
    by_cases h : t < 2000
    · exact decimal_energy_base t ht h
    have f := funded t (by omega)
    rw [replay_eq,show 261+(t-261) = t by omega] at f
    let p := pairs (digits 10 (state t))
    change 10*p.length < credit (p.take (38*p.length/100)) at f
    have sy := (real_run _ (span 196 t (by decide)).1).2.2.1
    have a := outside p ((symmetric_iff p).mpr sy) (38*p.length/100) (by omega)
    have b := identity p
    change 9*p.sum < (p.map fun x => x*x).sum
    omega
  exact ⟨tail,decimal_energy_reduction tail⟩

/-- In particular the previous rich-row conjecture alone would close the problem. -/
theorem decimal_rich_alone
    (h : ∀ t, 2000 ≤ t → rich (replay (t-261))) :
    (∀ t, 261 ≤ t → 9*mirrorMass (state t) < mirrorEnergy (state t)) ∧
    (∀ t, 0 < t → ¬ IsPalindrome 10 (state t)) := by
  apply decimal_single_credit_tail
  intro t ht
  have e := h t ht
  unfold rich at e
  unfold portion
  omega

theorem decimal_score_tail
    (h : ∀ t, 2000 ≤ t →
      10*(replay (t-261)).length < score (portion (replay (t-261)))) :
    (∀ t, 261 ≤ t → 9*mirrorMass (state t) < mirrorEnergy (state t)) ∧
    (∀ t, 0 < t → ¬ IsPalindrome 10 (state t)) := by
  apply decimal_single_credit_tail
  intro t ht
  exact Nat.lt_of_lt_of_le (h t ht) (decompose _ (root_bound _)).2

/-- An unconditional finite result, including every step below 2000. -/
theorem decimal_no_hit_before_2000 (t : Nat) (ht : 0 < t) (lt : t < 2000) :
    ¬ IsPalindrome 10 (decimalOrbit 196 t) := by
  cases t with
  | zero => omega
  | succ t =>
    intro hit
    by_cases h : t < 261
    · exact decimal_196_initial ⟨t+1,ht,by omega,hit⟩
    have pos := (span 196 t (by decide)).1
    have a := decimal_energy_base t (by omega) (by omega)
    have b := decimal_energy_base (t+1) (by omega) lt
    rw [decimalOrbit] at hit b
    rcases decimal_energy_dichotomy _ pos hit with u|u <;> omega

end Continuum
