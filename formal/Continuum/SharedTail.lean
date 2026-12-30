import Continuum.InsideCredit
import Continuum.CreditTail
import Continuum.WindowSound

namespace Continuum
open EnergySearch FoldInverse Bands InsideCredit Renewal Inherit

theorem decimal_extended_base :
    (∀ t, 261 ≤ t → t < 2025 →
      9*mirrorMass (decimalOrbit 196 t) < mirrorEnergy (decimalOrbit 196 t)) ∧
    (∀ t, 0 < t → t < 2025 → ¬ IsPalindrome 10 (decimalOrbit 196 t)) := by
  have win := decimal_2000_window _ (span 196 2000 (by decide)).1
    ⟨rfl, fun _ _ _ => rfl⟩
  have safe (t : Nat) (lo : 261 ≤ t) (hi : t < 2025) :
      9*mirrorMass (decimalOrbit 196 t) < mirrorEnergy (decimalOrbit 196 t) := by
    by_cases e : t < 2000
    · exact decimal_energy_base t lo e
    have h := win.1 (t-2000) (by omega)
    rw [shift,show 2000+(t-2000) = t by omega] at h
    exact h
  refine ⟨safe,?_⟩
  intro t pos hi
  by_cases e : t < 2000
  · exact decimal_no_hit_before_2000 t pos e
  cases t with
  | zero => omega
  | succ t =>
    intro hit
    have a := safe t (by omega) (by omega)
    have b := safe (t+1) (by omega) hi
    rw [decimalOrbit] at hit b
    rcases decimal_energy_dichotomy _ (span 196 t (by decide)).1 hit with u|u <;> omega

namespace SharedTail

/-- The trial seed can have arbitrary digits between the two observed parts. -/
def pays (n d a b : Nat) : Prop :=
  ∃ m u v, 0 < m ∧ Agree (row m) (row n) a b ∧ Track m a b d u v ∧
    u ≤ v ∧ v+v ≤ (row (decimalOrbit m d)).length ∧
    20*(row (decimalOrbit m d)).length < known (row (decimalOrbit m d)) u v

theorem sound {n d a b : Nat} (pos : 0 < n) (ok : pays n d a b) :
    9*mirrorMass (decimalOrbit n d) < mirrorEnergy (decimalOrbit n d) := by
  obtain ⟨m,u,v,pm,h,path,le,fit,pay⟩ := ok
  exact decimal_inner_payment (span n d pos).1 (decimal_shared_bands pm pos h path) le fit pay

/-- One loss defeats every trial completion on every earlier split. -/
theorem all_unpaid {t : Nat} (bad : EnergyLoss t) (d : Nat) (le : d ≤ t) (a b : Nat) :
    ¬ pays (state (t-d)) d a b := by
  intro ok
  have h := sound (span 196 (t-d) (by decide)).1 ok
  rw [shift,Nat.sub_add_cancel le] at h
  exact Nat.not_lt_of_ge bad.low h

def fullWindow (t : Nat) : Prop :=
  let n := state (t-needed t)
  pays n (needed t) (width n / 4) (3*width n / 10)

end SharedTail
open SharedTail

/-- The two tests may alternate. Only a weak exterior calls for a window. -/
theorem decimal_shared_tail
    (repair : ∀ t, 2025 ≤ t →
      EnergyBarrier.credit (Residual.portion (row (state t))) ≤ 10*width (state t) →
      fullWindow t) :
    (∀ t, 261 ≤ t → 9*mirrorMass (state t) < mirrorEnergy (state t)) ∧
    (∀ t, 0 < t → ¬ IsPalindrome 10 (state t)) := by
  have tail := decimal_energy_no_loss (by
    intro t loss
    have ht : 2025 ≤ t := by
      apply Nat.le_of_not_gt
      intro small
      exact Nat.not_lt_of_ge loss.low (decimal_extended_base.1 t loss.late (by omega))
    have weak : EnergyBarrier.credit (Residual.portion (row (state t))) ≤ 10*width (state t) := by
      unfold Residual.portion row
      rw [RA.pairs_length]
      exact loss.budget _ (by unfold width state; omega)
    have le : needed t ≤ t := by unfold needed; omega
    exact all_unpaid loss (needed t) le _ _ (repair t ht weak))
  exact ⟨tail,decimal_energy_reduction tail⟩

end Continuum
