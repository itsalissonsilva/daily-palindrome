import Continuum.Residual

namespace Continuum
open RA Residual EnergySearch Inherit
namespace Transport

/-- A carry contributes its emitted digit and one more unit exactly when
    it starts a run. A propagated carry through a nine pays zero. -/
def payment {p y : List Nat} (r : Run p y 0) (i : Nat) : Nat :=
  if r.c (i+1) = 1 then digit y i + (1-r.c i) else 0

theorem column {p y : List Nat} (r : Run p y 0) (i : Nat) (lt : i < p.length) :
    digit p i - 9 = payment r i := by
  have := r.col i lt
  have := r.bound i lt
  have := r.bit i
  have := r.bit (i+1)
  unfold payment
  split <;> omega

theorem aggregate {p y : List Nat} (r : Run p y 0) (k : Nat) (hk : k ≤ p.length) :
    excess (p.take k) = ((List.range k).map (payment r)).sum := by
  unfold excess
  apply congrArg List.sum
  apply List.ext_getElem
  · simp [Nat.min_eq_left hk]
  intro i hi hj
  have lt : i < p.length := by simp only [List.length_map,List.length_take] at hi; omega
  simp only [List.getElem_map,List.getElem_range,List.getElem_take]
  rw [← get _ _ lt, column r i lt]

end Transport

theorem decimal_carry_payment (t : Nat) :
    ∃ r : Run (FoldInverse.row (state t)) (digits 10 (state (t+1))) 0,
      ∀ k ≤ width (state t),
        excess ((FoldInverse.row (state t)).take k) =
          ((List.range k).map (Transport.payment r)).sum := by
  obtain ⟨⟨r⟩,_⟩ := real_run _ (span 196 t (by decide)).1
  exact ⟨r,fun k hk => Transport.aggregate r k (by simpa [width,state] using hk)⟩

end Continuum
