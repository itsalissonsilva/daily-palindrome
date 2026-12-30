import Continuum.MaskedScore

namespace Continuum.MaskedScore

open RA FoldInverse WidthReturn EnergySearch

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 2048

theorem anchor : decimalOrbit 196 19 = 16403234045 := by decide +kernel

theorem swap_events : (events 16403234045).Perm (events 35232223253) := by
  decide +kernel

theorem swap_safe : Safe 35232223253 12 := by
  unfold Safe Free
  decide +kernel

theorem swap_free : Free (row (decimalOrbit 35232223253 12)) := by
  unfold Free
  decide +kernel

/-- The predicate may depend on time. Only its restriction to rows in S_12
    must be invariant under permutations of the event list. -/
theorem histogram_obstruction (P : Nat → Nat → Prop)
    (protect : ∀ t n, 0 < n → P t n → ¬ Free (row n))
    (step : ∀ t n, 0 < n → P t n → P (t+1) (reverseAdd n))
    (symm : ∀ t n m, 0 < n → 0 < m → Safe n 12 → Safe m 12 →
      (events n).Perm (events m) → P t n → P t m) : ¬ P 0 196 := by
  have run (t n : Nat) (pos : 0 < n) (h : P t n) (k : Nat) :
      P (t+k) (decimalOrbit n k) := by
    induction k with
    | zero => exact h
    | succ k ih => exact step _ _ (span n k pos).1 ih
  intro h
  have ha : P 19 16403234045 := by
    rw [← anchor]
    exact run 0 196 (by decide) h 19
  have sa : Safe 16403234045 12 := by
    intro i _
    exact protect _ _ (span _ i (by decide : 0 < 16403234045)).1
      (run 19 16403234045 (by decide) ha i)
  have hb := symm 19 _ _ (by decide : 0 < 16403234045)
    (by decide : 0 < 35232223253) sa swap_safe swap_events ha
  exact protect _ _ (span 35232223253 12 (by decide)).1
    (run 19 35232223253 (by decide) hb 12) swap_free

end Continuum.MaskedScore
