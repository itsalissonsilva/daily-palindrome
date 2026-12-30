import Continuum.Endpoint

namespace Continuum
open RA EnergySearch EnergyBarrier Inherit Renewal Deficit Endpoint Rooted
namespace SplitBound

/-- Number of discarded columns beyond one per non-growth step.
    Truncation at zero also handles an already empty exterior. -/
def extra (t d : Nat) :=
  rad (t-d) + width (state t) - ((ray (t-d) d).length + d + width (state (t-d)))

def rich (p : List Nat) : Prop :=
  52*p.length < 5*credit (p.take (38*p.length/100))

theorem retained {t : Nat} (ht : 2000 ≤ t)
    (trim : 2*extra t (needed t) ≤ needed t) :
    38*width (state t)/100 ≤ (ray (t-needed t) (needed t)).length ∧
    5*cap t (needed t) ≤ 52*width (state t) := by
  have age := decimal_energy_age t (by omega)
  have le : needed t ≤ t := by unfold needed; omega
  have b := (span _ (needed t) (span 196 (t-needed t) (by decide)).1).2.2
  rw [shift, Nat.sub_add_cancel le] at b
  have c := (bounds (outer (decimalOrbit 196 t))).2
  unfold extra rad state at trim
  unfold cap state
  have r : 89*needed t ≤ t+199 := by unfold needed; omega
  constructor <;> omega

/-- Two local estimates at the oldest lag suffice for all starts
    whose projected horizon contains this endpoint. -/
theorem oldest {t : Nat} (ht : 2000 ≤ t)
    (trim : 2*extra t (needed t) ≤ needed t)
    (mass : rich (replay (t-261))) : paid t (needed t) := by
  have le : needed t ≤ t := by unfold needed; omega
  obtain ⟨size,cost⟩ := retained ht trim
  obtain ⟨p,_⟩ := fits t (needed t) le
  have eq := List.prefix_iff_eq_take.mp p
  let k := 38*width (state t)/100
  have cut := List.take_prefix k (ray (t-needed t) (needed t))
  have h := credit_le cut
  have part : (ray (t-needed t) (needed t)).take k =
      (FoldInverse.row (state t)).take k := by
    conv => lhs; arg 2; rw [eq]
    rw [List.take_take,Nat.min_eq_left size]
  rw [part] at h
  rw [rich,replay_eq,show 261+(t-261) = t by omega] at mass
  change 52*(FoldInverse.row (state t)).length <
      5*credit ((FoldInverse.row (state t)).take (38*(FoldInverse.row (state t)).length/100)) at mass
  have len : (FoldInverse.row (state t)).length = width (state t) := pairs_length _
  rw [len] at mass
  unfold k at h
  unfold paid seen
  omega

theorem quiet (N : Nat) (hN : 2000 ≤ N) (trim : ∀ t, N ≤ t → 2*extra t (needed t) ≤ needed t)
    (mass : ∀ t, N ≤ t → rich (replay (t-261))) (j : Nat) (hj : N ≤ j) :
    Probe.test j = true := by
  cases he : Probe.test j with
  | true => rfl
  | false =>
    obtain ⟨t,lt,near,bad⟩ := (failed (by omega : 260 ≤ j)).mp he
    have ht : 2000 ≤ t := by omega
    exact False.elim (bad (earlier (oldest ht (trim t (by omega)) (mass t (by omega)))
      (by unfold needed; omega) near))

end SplitBound
open SplitBound

/-- Conditional uniform control of the entire failure count. The two
    estimates after the cutoff and the finite prefix are hypotheses. -/
theorem decimal_failure_reduction (N : Nat) (hN : 2000 ≤ N)
    (base : ∀ t, 261 ≤ t → t ≤ N → misses Probe.test t < needed t)
    (trim : ∀ t, N ≤ t → 2*extra t (needed t) ≤ needed t)
    (mass : ∀ t, N ≤ t → rich (replay (t-261))) :
    (∀ t, N ≤ t → misses Probe.test t = misses Probe.test N) ∧
    (∀ t, 261 ≤ t → misses Probe.test t < needed t) ∧
    (∀ t, 261 ≤ t → 9*mirrorMass (state t) < mirrorEnergy (state t)) ∧
    (∀ t, 0 < t → ¬ IsPalindrome 10 (state t)) := by
  have fixed (t : Nat) (ht : N ≤ t) :
      misses Probe.test t = misses Probe.test N := by
    induction t with
    | zero => omega
    | succ t ih =>
      by_cases h : N ≤ t
      · rw [misses, quiet N hN trim mass t h, ih h]
        simp
      rw [show t+1 = N by omega]
  have b (t : Nat) (ht : 261 ≤ t) : misses Probe.test t < needed t := by
    by_cases h : t ≤ N
    · exact base t ht h
    rw [fixed t (by omega)]
    apply Nat.lt_of_lt_of_le (base N (by omega) (by omega))
    unfold needed
    omega
  exact ⟨fixed,b,decimal_renewal_test b⟩

end Continuum
