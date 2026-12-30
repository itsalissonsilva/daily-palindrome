import Continuum.CarryRun

namespace Continuum
namespace RA

/-- Low incoming carry, high outgoing carry, and, on growth, the shifted high digit. -/
structure Edge where
  low : Nat
  high : Nat
  shift : Option Nat
deriving Repr, DecidableEq

def Edge.next (e : Edge) (q v : Nat) : Nat :=
  (q + e.low) % 10 + e.shift.getD ((q+v) % 10)

def Edge.allows (e : Edge) (q t : Nat) : Prop :=
  q ≤ 18 ∧ ∃ v : Nat, v ≤ 1 ∧ (q+v)/10 = e.high ∧ t = e.next q v

def boundary {p y : List Nat} (r : Run p y 0) (k : Nat) : Edge :=
  ⟨r.c k, r.c (p.length-k),
    if r.c p.length = 0 then none else some (digit y (p.length-k))⟩

def pairAt (n k : Nat) := digit (pairs (digits 10 n)) k

/-- Every real step, even across an overflow, lifts the next hidden column. -/
theorem lift_column {p y : List Nat} (r : Run p y 0) (good : Good p)
    (sym : ∀ i < p.length, digit p i = digit p (p.length-1-i))
    (k : Nat) (hk : k < p.length) :
    (boundary r k).allows (digit p k) (digit (pairs y) k) := by
  have hs := r.size
  have hb := r.bit p.length
  have lo := r.col k hk
  have hi := r.col (p.length-1-k) (by omega)
  rw [← sym k hk, show p.length-1-k+1 = p.length-k by omega] at hi
  have := (r.valid k (by omega)).1
  have := (r.valid (p.length-1-k) (by omega)).1
  refine ⟨(good k hk).1, r.c (p.length-1-k), r.bit _, ?_, ?_⟩
  · simp only [boundary]; omega
  · rw [pair_at _ k (by omega)]
    by_cases h : r.c p.length = 0
    · simp only [boundary, Edge.next, h, ↓reduceIte, Option.getD]
      rw [show y.length = p.length by omega]
      omega
    · simp only [boundary, Edge.next, h, ↓reduceIte, Option.getD]
      rw [show y.length-1 = p.length by omega]
      omega

end RA
open RA

theorem decimal_backward_edge (n k : Nat) (hn : 0 < n) (hk : k < (digits 10 n).length) :
    ∃ r : Run (pairs (digits 10 n)) (digits 10 (reverseAdd n)) 0,
      (digits 10 (reverseAdd n)).length = (digits 10 n).length + r.c (digits 10 n).length ∧
      (boundary r k).allows (pairAt n k) (pairAt (reverseAdd n) k) := by
  obtain ⟨⟨r⟩, good, sym, _⟩ := real_run n hn
  exact ⟨r, by simpa using r.size, lift_column r good sym k (by simpa)⟩

end Continuum
