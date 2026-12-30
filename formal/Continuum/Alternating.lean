import Continuum.Criterion

namespace Continuum
open RA
namespace Alternating
set_option maxHeartbeats 1500000

def residues (m : Nat) (p q : List Nat) :=
  ∀ i < p.length, digit p i % m = digit q i % m

private theorem recover (a b u v : Nat) (ha : a < 10) (hb : b < 10)
    (shift : a + v = b + u ∨ u = v)
    (marks : (a % 4 = b % 4 ∧ (a+u)%5 = (b+v)%5) ∨
             (a % 5 = b % 5 ∧ (a+u)%4 = (b+v)%4)) :
    a = b := by
  have small : a%4 = b%4 ∨ a%5 = b%5 := by rcases marks with h|h; exact .inl h.1; exact .inr h.1
  have alt : a = b ∨ a+4=b ∨ b+4=a ∨ a+8=b ∨ b+8=a ∨ a+5=b ∨ b+5=a := by
    rcases small with h|h <;> omega
  rcases marks with h|h <;> rcases shift with d|d <;>
    rcases alt with r|r|r|r|r|r|r <;> omega

end Alternating
open Alternating

/-- The current carry trace and two consecutive residue rows, alternating
    moduli four and five, uniquely determine the emitted decimal digits. -/
theorem decimal_alternating_recovery {p q y z : List Nat}
    (r : Run p y 0) (s : Run q z 0) (sp : Sym p) (sq : Sym q)
    (w : p.length = q.length) (bits : ∀ i ≤ p.length, r.c i = s.c i)
    (obs : (residues 4 p q ∧ residues 5 (pairs y) (pairs z)) ∨
           (residues 5 p q ∧ residues 4 (pairs y) (pairs z))) :
    y = z := by
  have eq := bits p.length (by omega)
  have br := r.bit p.length
  have yr := r.size
  have zs := s.size
  rw [← w] at zs
  have len : y.length = z.length := by omega
  have col (i : Nat) (hi : i < p.length) :
      digit p i + digit z i = digit q i + digit y i := by
    have := r.col i hi
    have := s.col i (by omega)
    have := bits i (by omega)
    have := bits (i+1) hi
    omega
  have mirrorDiff (i : Nat) (hi : i < p.length) :
      digit y i + digit z (p.length-1-i) = digit z i + digit y (p.length-1-i) := by
    have h := col (p.length-1-i) (by omega)
    have b := sq i (by omega)
    rw [← w] at b
    rw [← sp i hi,← b] at h
    have := col i hi
    omega
  have last : digit y p.length = digit z p.length := by
    have h := s.last
    rw [← w] at h
    exact r.last.trans (eq.trans h.symm)
  have one (i : Nat) (hi : i < p.length)
      (prev : ∀ j, i = j+1 → digit y j = digit z j) : digit y i = digit z i := by
    apply Alternating.recover _ _ (digit y (y.length-1-i)) (digit z (y.length-1-i))
      (r.bound i hi) (s.bound i (by omega))
    · by_cases growth : r.c p.length = 0
      · left
        rw [show y.length = p.length by omega]
        exact mirrorDiff i hi
      · right
        cases i with
        | zero => rwa [show y.length-1-0 = p.length by omega]
        | succ j =>
          rw [show y.length-1-(j+1) = p.length-1-j by omega]
          have := mirrorDiff j (by omega)
          have := prev j rfl
          omega
    · have link := col i hi
      rcases obs with h|h
      · left
        have m := h.1 i hi
        have n := h.2 i (by rw [pairs_length]; omega)
        rw [pair_at _ _ (by omega), pair_at _ _ (by omega), ← len] at n
        exact ⟨by omega,n⟩
      · right
        have m := h.1 i hi
        have n := h.2 i (by rw [pairs_length]; omega)
        rw [pair_at _ _ (by omega), pair_at _ _ (by omega), ← len] at n
        exact ⟨by omega,n⟩
  have same (i : Nat) (hi : i < p.length) : digit y i = digit z i := by
    induction i with
    | zero => exact one _ hi (by intros; omega)
    | succ i ih => exact one _ hi (by intro j hj; rw [show j = i by omega]; exact ih (by omega))
  apply List.ext_getElem len
  intro i hi hj
  rw [← get _ _ hi, ← get _ _ hj]
  by_cases h : i < p.length
  · exact same i h
  · rwa [show i = p.length by omega]

end Continuum
