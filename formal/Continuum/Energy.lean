import Continuum.Criterion

namespace Continuum
open RA

/-- S and Q count both positions of a noncentral mirror pair. -/
def mirrorMass (n : Nat) := (pairs (digits 10 n)).sum
def mirrorEnergy (n : Nat) := ((pairs (digits 10 n)).map fun a => a*a).sum

private theorem energy_le (l : List Nat) (b : Nat)
    (h : ∀ i < l.length, digit l i ≤ b) :
    (l.map fun a => a*a).sum ≤ b * l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : a ≤ b := by simpa using h 0 (by simp)
    have ht : ∀ i < l.length, digit l i ≤ b := by
      intro i hi
      simpa using h (i+1) (by simpa)
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right a ha) (ih ht)

private theorem small_output {p y : List Nat} (r : Run p y 0) (sp : Special p) :
    ∀ i < y.length, digit y i ≤ 2 := by
  intro i hi
  by_cases h : i < p.length
  · have := r.col i h
    have := r.bit i
    have := r.bit (i+1)
    have := r.bound i h
    rcases sp i h with h0 | h11 <;> omega
  · have := r.size
    have hb := r.bit p.length
    rw [show i = p.length by omega, r.last]
    omega

/-- A hit forces low energy on at least one side of the addition. -/
theorem decimal_energy_dichotomy (n : Nat) (hn : 0 < n)
    (hit : IsPalindrome 10 (reverseAdd n)) :
    mirrorEnergy n ≤ 9 * mirrorMass n ∨
    mirrorEnergy (reverseAdd n) ≤ 4 * mirrorMass (reverseAdd n) := by
  rcases (decimal_palindrome_criterion n hn).mp hit with free | sp
  · left
    apply energy_le
    intro i hi
    exact Nat.le_of_lt_succ (free i hi)
  · right
    obtain ⟨⟨r⟩, _⟩ := real_run n hn
    have bd := small_output r sp
    apply energy_le
    rw [pairs_length]
    intro i hi
    rw [pair_at _ _ hi]
    exact Nat.add_le_add (bd i hi) (bd _ (by omega))

private theorem orbit_positive (t : Nat) : 0 < decimalOrbit 196 t := by
  induction t with
  | zero => decide
  | succ t ih => rw [decimalOrbit, reverseAdd]; omega

private def clearSteps : Nat → List Nat → Bool
  | 0, _ => true
  | t+1, ds =>
    let y := addCols (pairs ds) 0
    (y != y.reverse) && clearSteps t y

private theorem clearSteps_sound (k n : Nat) (hn : 0 < n)
    (h : clearSteps k (digits 10 n) = true) :
    ∀ t, 0 < t → t ≤ k → ¬ IsPalindrome 10 (decimalOrbit n t) := by
  induction k generalizing n with
  | zero => intro t ht hk; omega
  | succ k ih =>
    obtain ⟨_,good,_⟩ := real_run n hn
    let r := run _ 0 good (by omega)
    have hp : 0 < reverseAdd n := by unfold reverseAdd; omega
    have eq : digits 10 (reverseAdd n) = addCols (pairs (digits 10 n)) 0 := by
      have hc := canonical _ r.valid (reverseAdd n + 1) (by rw [decimal_mirror_add_correct]; omega)
      rw [decimal_mirror_add_correct] at hc
      simpa [digits, Nat.ne_of_gt hp] using hc
    simp only [clearSteps, ← eq, Bool.and_eq_true, bne_iff_ne] at h
    rintro (_|t) ht hk
    · omega
    cases t with
    | zero => exact h.1
    | succ j =>
      have shift (i : Nat) : decimalOrbit n (i+1) = decimalOrbit (reverseAdd n) i := by
        induction i with
        | zero => rfl
        | succ i hi => exact congrArg reverseAdd hi
      rw [shift]
      exact ih _ hp h.2 _ (by omega) (by omega)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem checked_initial : clearSteps 261 (digits 10 196) = true := by
  decide +kernel

theorem decimal_196_initial : ¬ PositiveHit 196 261 := by
  rintro ⟨t,ht,hk,pal⟩
  exact clearSteps_sound 261 196 (by decide) checked_initial t ht hk pal

/-- The inequality is a hypothesis. No separate exclusion of Q = 11 S is needed. -/
theorem decimal_energy_reduction
    (tail : ∀ t : Nat, 261 ≤ t →
      9 * mirrorMass (decimalOrbit 196 t) < mirrorEnergy (decimalOrbit 196 t)) :
    ∀ t : Nat, 0 < t → ¬ IsPalindrome 10 (decimalOrbit 196 t) := by
  rintro (_ | t) ht pal
  · omega
  by_cases h : t < 261
  · exact decimal_196_initial ⟨t+1, ht, by omega, pal⟩
  have a := tail t (by omega)
  have b := tail (t+1) (by omega)
  rw [decimalOrbit] at b
  rcases decimal_energy_dichotomy _ (orbit_positive t) pal with x | y <;> omega

end Continuum
