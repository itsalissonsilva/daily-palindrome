import Continuum.Pairing
import Continuum.Adaptive
import Continuum.CreditTail

namespace Continuum
open RA EnergySearch EnergyBarrier Inherit Residual Rooted Renewal Deficit
open Endpoint Adaptive Pairing SwitchCredit

namespace ExteriorDecision

def nines (p : List Nat) (k : Nat) :=
  ((List.range k).map fun i => if digit p i = 9 then 1 else 0).sum

/-- With no shift, equal input sums give output digits at distance at most one,
    unless the sum is exactly nine. -/
theorem aligned {p y : List Nat} (r : Run p y 0) (sym : p = p.reverse)
    (same : y.length = p.length) (k : Nat) (hk : k ≤ p.length) :
    acc spread y k ≤ k+80*nines p k := by
  induction k with
  | zero => simp [acc,nines]
  | succ k ih =>
    have prev := ih (by omega)
    have lt : k < p.length := by omega
    let j := p.length-1-k
    have hj : j < p.length := by unfold j; omega
    have a := r.col k lt
    have b := r.col j hj
    have eq : digit p k = digit p j := (symmetric_iff _).mp sym _ lt
    have := r.bit k
    have := r.bit j
    have := r.bit (k+1)
    have := r.bit (j+1)
    have := r.bound k lt
    have := r.bound j hj
    have s : spread (digit y k) (digit y j) ≤ 1+80*(if digit p k = 9 then 1 else 0) := by
      unfold spread
      split
      · have small : dist (digit y k) (digit y j) ≤ 9 := by unfold dist; omega
        exact Nat.mul_le_mul small small
      · have small : dist (digit y k) (digit y j) ≤ 1 := by unfold dist; omega
        exact Nat.mul_le_mul small small
    unfold acc nines at prev ⊢
    rw [same] at prev ⊢
    simp only [List.range_succ,List.map_append,List.map_singleton,List.sum_append,List.sum_singleton]
    unfold j at s
    omega

def allowance (i : Nat) :=
  if (emitted i).length = (replay i).length then cut i + 80*nines (replay i) (cut i)
  else U i

theorem controls (i : Nat) : V i ≤ allowance i := by
  unfold allowance
  split
  · rename_i same
    have good : Good (replay i) := by
      rw [replay_eq]
      exact (real_run _ (span 196 _ (by decide)).1).2.1
    have sym : replay i = (replay i).reverse := by
      rw [replay_eq]
      exact (symmetric_iff _).mpr (real_run _ (span 196 _ (by decide)).1).2.2.1
    exact aligned (run _ 0 good (by decide)) sym same _ (by unfold cut; omega)
  · exact (linked i).2.1

def passes (i : Nat) : Prop :=
  10*(replay (i+1)).length + 60*cut i + allowance i < M i

theorem payment {i : Nat} (h : passes i) :
    10*(replay (i+1)).length < credit (portion (replay (i+1))) := by
  have := controls i
  have := (linked i).1
  unfold passes at h
  omega

end ExteriorDecision
open ExteriorDecision

/-- At each endpoint choose either the incoming digit inequality or a
    path-dependent funding witness. Neither is assumed below the cutoff. -/
theorem decimal_exterior_decision
    (cover : ∀ t, 2000 ≤ t → passes (t-262) ∨ funded t (needed t)) :
    (∀ t, 261 ≤ t → 9*mirrorMass (state t) < mirrorEnergy (state t)) ∧
    (∀ t, 0 < t → ¬ IsPalindrome 10 (state t)) := by
  have tail := decimal_energy_no_loss (by
    intro t loss
    have ht : 2000 ≤ t := by
      apply Nat.le_of_not_gt
      intro small
      exact Nat.not_lt_of_ge loss.low (decimal_energy_base t loss.late (by omega))
    rcases cover t ht with h|h
    · have e := payment h
      rw [replay_eq,show 261+(t-262+1) = t by omega] at e
      unfold portion FoldInverse.row at e
      rw [pairs_length] at e
      exact Nat.not_lt_of_ge (loss.budget _ (by unfold width; omega)) e
    · have le : needed t ≤ t := by unfold needed; omega
      have ok := (Adaptive.exact t _ le).mpr h
      have floor := growth_floor t _ le
      have r : 3 ≤ needed t := by unfold needed; omega
      have f := fits t _ le
      have b := loss.budget _ f.2
      have eq := List.prefix_iff_eq_take.mp f.1
      unfold FoldInverse.row state at eq
      rw [← eq] at b
      unfold paid seen at ok
      unfold state at floor
      omega)
  exact ⟨tail,decimal_energy_reduction tail⟩

end Continuum
