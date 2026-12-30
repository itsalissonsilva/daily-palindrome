import Continuum.Residual
namespace Continuum

open Renewal Endpoint SplitBound Rooted Trail

namespace Windows

/-- Endpoint t charges only the starts whose projection is unpaid there. -/
def charges (j t : Nat) : Prop :=
  j < t ∧ t-j ≤ needed t ∧ ¬ paid t (t-j)

theorem interval {i j t : Nat} (h : charges j t)
    (lo : t-needed t ≤ i) (hi : i ≤ j) : charges i t := by
  obtain ⟨a,b,c⟩ := h
  exact ⟨by omega,by omega,fun p => c (earlier p (by omega) (by omega))⟩

/-- For large endpoints one may conservatively flag all eligible starts
    when either sufficient estimate is unavailable. Early charges stay exact. -/
def risk (j t : Nat) : Prop :=
  j < t ∧ t-j ≤ needed t ∧
  (if t < 2000 then ¬paid t (t-j) else
    2*counted (t-needed t) (needed t) > needed t ∨ ¬rich (replay (t-261)))

theorem inside {j t : Nat} (bad : charges j t) : risk j t := by
  obtain ⟨lt,near,np⟩ := bad
  refine ⟨lt,near,?_⟩
  split
  · exact np
  have ht : 2000 ≤ t := by omega
  by_cases over : 2*counted (t-needed t) (needed t) > needed t
  · exact Or.inl over
  right
  intro h
  exact np (earlier (oldest ht ((decimal_retention_iff t ht).mpr (by omega)) h)
    (by unfold needed; omega) near)

/-- Count each affected start once even when several endpoints charge it.
    The existential quantifier is bounded by that start's lookahead. -/
def affected (p : Nat → Nat → Prop) (j : Nat) :=
  260 ≤ j ∧ ∃ t, t ≤ j+horizon j ∧ p j t

open Classical in
noncomputable def tally (p : Nat → Nat → Prop) : Nat → Nat
  | 0 => 0
  | j+1 => tally p j + if affected p j then 1 else 0

theorem exact_start (j : Nat) :
    affected charges j ↔ 260 ≤ j ∧ Probe.test j = false := by
  constructor
  · rintro ⟨h,t,_,p⟩
    exact ⟨h,(failed h).mpr ⟨t,p⟩⟩
  · rintro ⟨h,x⟩
    obtain ⟨t,lt,near,np⟩ := (failed h).mp x
    refine ⟨h,t,?_,lt,near,np⟩
    unfold needed at near
    unfold horizon
    omega

theorem exact_count (n : Nat) : tally charges n = misses Probe.test n := by
  induction n with
  | zero => rfl
  | succ j ih =>
    rw [tally,misses,ih]
    by_cases h : affected charges j
    · rw [ite_eq_left h,ite_eq_left ((exact_start j).mp h)]
    rw [ite_eq_right h,ite_eq_right (mt (exact_start j).mpr h)]

theorem upper (n : Nat) : tally charges n ≤ tally risk n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    rw [tally,tally]
    have inc : affected charges j → affected risk j := by
      rintro ⟨h,t,l,p⟩
      exact ⟨h,t,l,inside p⟩
    by_cases h : affected charges j
    · rw [ite_eq_left h,ite_eq_left (inc h)]
      omega
    rw [ite_eq_right h]
    omega

end Windows
open Windows

theorem decimal_exception_union
    (budget : ∀ t, 261 ≤ t → tally risk t < needed t) :
    (∀ t, 261 ≤ t → misses Probe.test t < needed t) ∧
    (∀ t, 261 ≤ t → 9*mirrorMass (decimalOrbit 196 t) < mirrorEnergy (decimalOrbit 196 t)) ∧
    (∀ t, 0 < t → ¬ IsPalindrome 10 (decimalOrbit 196 t)) := by
  have count (t : Nat) (ht : 261 ≤ t) : misses Probe.test t < needed t := by
    rw [← exact_count]
    exact Nat.lt_of_le_of_lt (upper t) (budget t ht)
  exact ⟨count,decimal_renewal_test count⟩

end Continuum
