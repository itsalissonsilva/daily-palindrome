import Continuum.Criterion

namespace Continuum
open RA

namespace BlockObstruction

/-- Each token can describe any finite shared portion of a predecessor
    and its successor. Input n stands for the predecessor of the tested row. -/
def covered {α : Type} (tokens : Nat → List α) (anchor : Nat) : Prop :=
  ∀ u ∈ tokens anchor, ∃ n d, 0 < n ∧ u ∈ tokens n ∧
    Free (pairs (digits 10 (reverseAdd (decimalOrbit n d))))

theorem persist (I : Nat → Nat → Prop) (closed : ∀ t n, I t n → I (t+1) (reverseAdd n))
    (t n : Nat) (entry : I t n) (d : Nat) : I (t+d) (decimalOrbit n d) := by
  induction d with
  | zero => exact entry
  | succ d ih => exact closed _ _ ih

end BlockObstruction
open BlockObstruction

/-- A family of concrete failure paths covering all tokens at one checkpoint
    rules out even time-dependent invariants with this existential entry rule.
    The cover of 413 specific windows is checked separately in Python. -/
theorem decimal_block_obstruction {α : Type} (tokens : Nat → List α)
    (cover : covered tokens (decimalOrbit 196 1999))
    (I : Nat → Nat → Prop)
    (initial : I 2000 (decimalOrbit 196 1999))
    (localEntry : ∃ good : α → Prop, ∀ n, 0 < n →
        (I 2000 n ↔ ∃ u ∈ tokens n, good u))
    (closed : ∀ t n, I t n → I (t+1) (reverseAdd n))
    (safe : ∀ t n, I t n → ¬ Free (pairs (digits 10 (reverseAdd n)))) : False := by
  have pos (t : Nat) : 0 < decimalOrbit 196 t := by
    induction t with
    | zero => exact Nat.zero_lt_succ _
    | succ t ih => exact Nat.lt_of_lt_of_le ih (Nat.le_add_right _ _)
  obtain ⟨good, rule⟩ := localEntry
  obtain ⟨u,member,ok⟩ := (rule _ (pos 1999)).mp initial
  obtain ⟨n,d,p,h,hit⟩ := cover u member
  have start := (rule n p).mpr ⟨u,h,ok⟩
  exact safe _ _ (persist I closed _ _ start d) hit

end Continuum
