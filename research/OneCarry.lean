import Continuum.CreditTail

namespace Continuum
open RA EnergySearch

/-- One mirror sum at least ten forces a carry. Conversely the first carry
    cannot be propagated, so it has a mirror sum at least ten. -/
def HasLargePair (n : Nat) : Prop :=
  ∃ i < (pairs (digits 10 n)).length, 10 ≤ digit (pairs (digits 10 n)) i

theorem decimal_large_iff (n : Nat) :
    HasLargePair n ↔ ¬Free (pairs (digits 10 n)) := by
  constructor
  · rintro ⟨i,hi,b⟩ f
    exact Nat.not_lt_of_ge b (f i hi)
  · intro h
    apply Classical.byContradiction
    intro small
    apply h
    intro i hi
    exact Nat.lt_of_not_ge fun e => small ⟨i,hi,e⟩

theorem decimal_special_next_free (n : Nat) (pos : 0 < n)
    (sp : Special (pairs (digits 10 n))) :
    Free (pairs (digits 10 (reverseAdd n))) := by
  obtain ⟨⟨r⟩,_⟩ := real_run n pos
  have small (i : Nat) (hi : i < (digits 10 (reverseAdd n)).length) :
      digit (digits 10 (reverseAdd n)) i ≤ 2 := by
    let p := pairs (digits 10 n)
    by_cases h : i < p.length
    · have := r.col i h
      have := r.bit i
      have := r.bit (i+1)
      have := r.bound i h
      rcases sp i h with a|a <;> omega
    · have sz := r.size
      have bit := r.bit p.length
      have eq : i = p.length := by unfold p at *; omega
      rw [eq,r.last]
      exact Nat.le_trans bit (by decide)
  unfold Free
  rw [pairs_length]
  intro i hi
  rw [pair_at _ _ hi]
  exact Nat.lt_of_le_of_lt (Nat.add_le_add (small _ hi) (small _ (by omega))) (by decide)

/-- No energy lower bound or independent exclusion of the special branch
    is needed. Input 1999 covers a hypothetical hit at output 2000. -/
theorem decimal_one_carry_iff :
    (∀ t, 0 < t → ¬ IsPalindrome 10 (decimalOrbit 196 t)) ↔
    (∀ t, 1999 ≤ t → HasLargePair (decimalOrbit 196 t)) := by
  constructor
  · intro avoid t _
    apply (decimal_large_iff _).mpr
    intro f
    exact avoid (t+1) (by omega)
      ((decimal_palindrome_criterion _ (span 196 t (by decide)).1).mpr (.inl f))
  · intro witness t pos
    by_cases h : t < 2000
    · exact decimal_no_hit_before_2000 t pos h
    cases t with
    | zero => omega
    | succ t =>
      intro hit
      have hp := (span 196 t (by decide)).1
      rcases (decimal_palindrome_criterion _ hp).mp hit with free|sp
      · exact (decimal_large_iff _).mp (witness t (by omega)) free
      · exact (decimal_large_iff _).mp (witness (t+1) (by omega))
          (decimal_special_next_free _ hp sp)

end Continuum

#print axioms Continuum.decimal_one_carry_iff
