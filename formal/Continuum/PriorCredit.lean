import Continuum.FoldInverse
import Continuum.EnergyLoss

namespace Continuum
open RA EnergySearch EnergyBarrier FoldInverse
namespace PriorCredit

def eligible (t : Nat) (p : List Nat) : Bool :=
  decide (2*p.length+29 ≤ t ∧ t+199 ≤ 4*p.length ∧ 20*p.length < credit p)

/-- Every preceding step must use one common folded row. -/
def feasible : Nat → Nat → List Nat → Bool
  | 0, _, _ => true
  | d+1, t, z => (parents z).any fun p => eligible (t-1) p && feasible d (t-1) p

/-- Only the missing credit matters once the carry boundaries agree.
    A shared continuation that pays the larger debts pays the smaller ones. -/
def pays (need supply : Nat → Nat) : Prop := ∀ j, need j ≤ supply j

theorem dominates {small large : Nat → Nat} (h : ∀ j, small j ≤ large j)
    (now later : Nat → Nat) (ok : pays (fun j => large j - now j) later) :
    pays (fun j => small j - now j) later := by
  intro j
  exact Nat.le_trans (Nat.sub_le_sub_right (h j) (now j)) (ok j)

private theorem prior {t : Nat} (loss : EnergyLoss t) (j : Nat) (lo : 261 ≤ j) (hi : j < t) :
    eligible j (row (decimalOrbit 196 j)) = true := by
  have age := decimal_energy_age j lo
  have e := loss.early j lo hi
  have eq := identity (pairs (digits 10 (decimalOrbit 196 j)))
  rw [pairs_length] at eq
  unfold mirrorMass mirrorEnergy at e
  unfold width at age
  unfold eligible FoldInverse.row
  rw [decide_eq_true_eq,pairs_length]
  omega

theorem reaches {t : Nat} (loss : EnergyLoss t) (d j : Nat)
    (lo : 261+d ≤ j) (hi : j ≤ t) :
    feasible d j (row (decimalOrbit 196 j)) = true := by
  induction d generalizing j with
  | zero => rfl
  | succ d ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [feasible]
      apply List.any_eq_true.mpr
      have pos := (span 196 j (by decide)).1
      refine ⟨_, parent_real _ pos, ?_⟩
      rw [Bool.and_eq_true]
      exact ⟨prior loss j (by omega) (by omega), ih j (by omega) (by omega)⟩

end PriorCredit
open PriorCredit

theorem decimal_credit_ancestry {t : Nat} (loss : EnergyLoss t) :
    credit (row (decimalOrbit 196 t)) ≤ 20 * width (decimalOrbit 196 t) ∧
    ∀ d, 261+d ≤ t → feasible d t (row (decimalOrbit 196 t)) = true := by
  refine ⟨?_, fun d hd => reaches loss d t hd (by omega)⟩
  have e := loss.low
  have h := identity (pairs (digits 10 (decimalOrbit 196 t)))
  rw [pairs_length] at h
  unfold mirrorMass mirrorEnergy at e
  unfold FoldInverse.row width
  omega

end Continuum
