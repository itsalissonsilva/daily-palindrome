import Continuum.PriorCredit

namespace Continuum
open RA EnergySearch EnergyBarrier CreditSearch PriorCredit

namespace Renewal

/-- Slots before the anchor are ignored. The bit marks an available proof,
    not the actual sign of the future gap. -/
def misses (ok : Nat → Bool) : Nat → Nat
  | 0 => 0
  | j+1 => misses ok j + if 260 ≤ j ∧ ok j = false then 1 else 0

def horizon (j : Nat) := (j+199)/88

def reliable (ok : Nat → Bool) : Prop :=
  ∀ j, 260 ≤ j → ok j = true → covers j (horizon j)

def needed (t : Nat) := min (t-260) ((t+199)/89)

/-- A low endpoint forces all probes in the preceding interval to fail. -/
theorem forced {ok : Nat → Bool} (safe : reliable ok) {t : Nat}
    (low : mirrorEnergy (decimalOrbit 196 t) ≤ 9 * mirrorMass (decimalOrbit 196 t))
    (j : Nat) (start : 260 ≤ j) (before : j < t) (near : t-j ≤ needed t) :
    ok j = false := by
  cases he : ok j with
  | false => rfl
  | true =>
    unfold needed at near
    obtain ⟨w,c,m,p⟩ := safe j start he (t-j) (by omega) (by unfold horizon; omega)
    have h := sound p m
    rw [shift, show j + (t-j) = t by omega] at h
    omega

theorem charge {ok : Nat → Bool} (safe : reliable ok) {t : Nat} (ht : 261 ≤ t)
    (low : mirrorEnergy (decimalOrbit 196 t) ≤ 9 * mirrorMass (decimalOrbit 196 t)) :
    misses ok t = misses ok (t-needed t) + needed t := by
  let a := t-needed t
  have size : a + needed t = t ∧ 260 ≤ a := by unfold a needed; omega
  have all : ∀ i, i ≤ needed t → misses ok (a+i) = misses ok a + i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      have e := forced safe low (a+i) (by omega) (by omega) (by omega)
      rw [← Nat.add_assoc, misses, ite_eq_left ⟨by omega, e⟩, ih (by omega), Nat.add_assoc]
  have h := all (needed t) (by omega)
  rw [size.1] at h
  exact h

/-- Combining the necessary backward filter with the density obstruction.
    The oldest tested ancestor is the true step-261 row for a real loss. -/
theorem joint {ok : Nat → Bool} (safe : reliable ok) {t : Nat} (h : EnergyLoss t) :
    misses ok t = misses ok (t-needed t) + needed t ∧
    credit (FoldInverse.row (decimalOrbit 196 t)) ≤ 20 * width (decimalOrbit 196 t) ∧
    feasible (t-261) t (FoldInverse.row (decimalOrbit 196 t)) = true := by
  have a := decimal_credit_ancestry h
  exact ⟨charge safe h.late h.low, a.1, a.2 _ (by have := h.late; omega)⟩

/-- At an actual first loss the deficit grows at least linearly with
    the delay, even if every hidden column were recovered. -/
theorem forced_shortfall {t : Nat} (loss : EnergyLoss t)
    (j d k : Nat) (atTime : j+d = t)
    (len : k+k ≤ width (decimalOrbit 196 t)) :
    let n := decimalOrbit 196 j
    let p := FoldInverse.row (decimalOrbit 196 t)
    credit (p.take k) + 5*d + 5*fast (outer n) ≤ 10*(width n+d) + 15 := by
  have b := loss.budget k len
  have pos := (span 196 j (by decide)).1
  have a := (span _ d pos).2.1
  rw [shift, atTime] at a
  have c := (bounds (outer (decimalOrbit 196 t))).1
  dsimp only [FoldInverse.row]
  omega

end Renewal
open Renewal

/-- An aggregate bound on failed probes suffices. No enumeration of an
    infinite sequence of successful checkpoints is required. -/
theorem decimal_sparse_renewal (ok : Nat → Bool) (safe : reliable ok)
    (budget : ∀ t, 261 ≤ t → misses ok t < needed t) :
    (∀ t, 261 ≤ t → 9 * mirrorMass (decimalOrbit 196 t) < mirrorEnergy (decimalOrbit 196 t)) ∧
    (∀ t, 0 < t → ¬ IsPalindrome 10 (decimalOrbit 196 t)) := by
  have result : ∀ t, 261 ≤ t →
      9 * mirrorMass (decimalOrbit 196 t) < mirrorEnergy (decimalOrbit 196 t) := by
    intro t ht
    have b := budget t ht
    by_cases h : mirrorEnergy (decimalOrbit 196 t) ≤ 9 * mirrorMass (decimalOrbit 196 t)
    · have := charge safe ht h
      omega
    omega
  exact ⟨result, decimal_energy_reduction result⟩

namespace Probe

/-- Length of the common prefix of the two projected rows. -/
def agree : List Nat → List Nat → Nat
  | u::us, v::vs => if u = v then agree us vs + 1 else 0
  | _, _ => 0

theorem same (u v : List Nat) :
    u.take (agree u v) = v.take (agree u v) := by
  induction u generalizing v with
  | nil => simp [agree]
  | cons x xs ih =>
    cases v with
    | nil => simp [agree]
    | cons y ys =>
      by_cases h : x = y
      · subst y; simp [agree, ih ys]
      · simp [agree,h]

def next (w : List Nat) :=
  (project w 0).take (agree (project w 0) (project w 1))

def pass : Nat → List Nat → Nat → Bool
  | 0, _, _ => true
  | d+1, w, c => decide (0 < w.length ∧ 10*(c+1) < credit (next w)) &&
      pass d (next w) (c+1)

theorem checked (h : Nat) (w : List Nat) (c : Nat) (ok : pass h w c = true)
    (j : Nat) (pos : 0 < j) (within : j ≤ h) : Excludes w c j := by
  induction h generalizing w c j with
  | zero => omega
  | succ h ih =>
    rw [pass, Bool.and_eq_true, decide_eq_true_eq] at ok
    cases j with
    | zero => omega
    | succ j =>
      have e : Excludes (next w) (c+1) j := by
        by_cases hz : j = 0
        · subst j; exact .terminal ok.1.2
        exact ih _ _ ok.2 _ (by omega) (by omega)
      apply Excludes.both ok.1.1
      · exact Excludes.trim e
      · unfold next at e
        rw [same] at e
        exact Excludes.trim e

def test (t : Nat) : Bool :=
  let n := decimalOrbit 196 t
  pass (horizon t) ((FoldInverse.row n).take (9*width n/20)) (width n)

theorem safe : reliable test := by
  intro t _ ok d hd le
  let n := decimalOrbit 196 t
  let k := 9*width n/20
  let w := (FoldInverse.row n).take k
  have len : w.length = k := by
    unfold w k FoldInverse.row width
    rw [List.length_take,pairs_length]
    omega
  refine ⟨w,width n, ?_,checked _ w _ ok d hd le⟩
  refine ⟨(span 196 t (by decide)).1,Nat.le_refl _,?_,?_⟩
  · rw [len]; unfold k n; omega
  · rw [len]; rfl

end Probe

/-- Only one numerical premise remains, on a specific computable predicate. -/
theorem decimal_renewal_test
    (budget : ∀ t, 261 ≤ t → misses Probe.test t < needed t) :
    (∀ t, 261 ≤ t → 9 * mirrorMass (decimalOrbit 196 t) < mirrorEnergy (decimalOrbit 196 t)) ∧
    (∀ t, 0 < t → ¬ IsPalindrome 10 (decimalOrbit 196 t)) :=
  decimal_sparse_renewal _ Probe.safe budget

/-- A local rescue rule. Even a full interval of failed probes is harmless
    if the candidate has excess credit or cannot pay for a linked history. -/
theorem decimal_local_renewal
    (rescue : ∀ t, 261 ≤ t →
      misses Probe.test t = misses Probe.test (t-needed t) + needed t →
      credit (FoldInverse.row (decimalOrbit 196 t)) ≤ 20 * width (decimalOrbit 196 t) →
      ∃ d, 261+d ≤ t ∧ feasible d t (FoldInverse.row (decimalOrbit 196 t)) = false) :
    (∀ t, 261 ≤ t → 9 * mirrorMass (decimalOrbit 196 t) < mirrorEnergy (decimalOrbit 196 t)) ∧
    (∀ t, 0 < t → ¬ IsPalindrome 10 (decimalOrbit 196 t)) := by
  have clear : ∀ t, ¬ EnergyLoss t := by
    intro t loss
    have h := joint Probe.safe loss
    obtain ⟨d, age, eliminated⟩ := rescue t loss.late h.1 h.2.1
    have path := (decimal_credit_ancestry loss).2 d age
    rw [eliminated] at path
    contradiction
  have tail := decimal_energy_no_loss clear
  exact ⟨tail, decimal_energy_reduction tail⟩

end Continuum
