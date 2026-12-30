import Continuum.Energy

namespace Continuum
open RA

namespace LocalEnergy

/-- Assume only the previous mirror sum is known. A 9 passes an unknown carry. -/
def optionDigit (p : List Nat) (i b : Nat) : Nat :=
  if i = p.length then 1 else
    (digit p i + if i = 0 then 0 else
      if digit p (i-1) = 9 then b else if digit p (i-1) < 9 then 0 else 1) % 10

def gap (v : Nat) : Int := (↑(v*v) : Int) - ↑(9*v)

def lower (p : List Nat) (w i : Nat) : Int :=
  let f := fun a b => gap (optionDigit p i a + optionDigit p (w-1-i) b)
  min (min (f 0 0) (f 0 1)) (min (f 1 0) (f 1 1))

def total : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | k+1, f => f 0 + total k (fun i => f (i+1))

def score (p : List Nat) (w : Nat) : Int := total w (lower p w)

private theorem total_le (k : Nat) (f g : Nat → Int)
    (h : ∀ i < k, f i ≤ g i) : total k f ≤ total k g := by
  induction k generalizing f g with
  | zero => simp [total]
  | succ k ih =>
    rw [total, total]
    exact Int.add_le_add (h 0 (by omega))
      (ih _ _ (fun i hi => h (i+1) (by omega)))

private theorem total_gap (l : List Nat) :
    total l.length (fun i => gap (digit l i)) =
    (↑((l.map fun a => (a*a : Nat)).sum) : Int) - ↑(9 * l.sum) := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    simp only [List.length_cons, total, digit_zero, digit_succ, List.map_cons,
      List.sum_cons, Nat.mul_add, ih]
    unfold gap
    omega

private theorem realized {p y : List Nat} (r : Run p y 0) (i : Nat) (hi : i < y.length) :
    optionDigit p i 0 = digit y i ∨ optionDigit p i 1 = digit y i := by
  have hs := r.size
  have hb := r.bit p.length
  by_cases he : i = p.length
  · subst i
    left
    rw [r.last]
    simp only [optionDigit, ite_true]
    omega
  have lt : i < p.length := by omega
  have col := r.col i lt
  have bd := r.bound i lt
  have bi := r.bit i
  simp only [optionDigit, ite_eq_right he]
  by_cases hz : i = 0
  · have hz' := r.init
    subst i
    simp only [ite_true]
    omega
  have prior := r.col (i-1) (by omega)
  rw [show i-1+1 = i by omega] at prior
  have prev := r.bit (i-1)
  have prevBound := r.bound (i-1) (by omega)
  simp only [ite_eq_right hz]
  by_cases hn : digit p (i-1) = 9
  · simp only [ite_eq_left hn]
    omega
  simp only [ite_eq_right hn]
  split <;> omega

private theorem score_le {p y : List Nat} (r : Run p y 0) :
    score p y.length ≤ (↑(((pairs y).map fun a => (a*a : Nat)).sum) : Int) -
      ↑(9 * (pairs y).sum) := by
  rw [← total_gap, pairs_length]
  apply total_le
  intro i hi
  rw [pair_at _ _ hi]
  have lo := realized r i hi
  have high := realized r (y.length-1-i) (by omega)
  simp only [lower]
  rcases lo with a | a <;> rcases high with b | b <;> rw [← a, ← b]
  · exact Int.le_trans (Int.min_le_left _ _) (Int.min_le_left _ _)
  · exact Int.le_trans (Int.min_le_left _ _) (Int.min_le_right _ _)
  · exact Int.le_trans (Int.min_le_right _ _) (Int.min_le_left _ _)
  · exact Int.le_trans (Int.min_le_right _ _) (Int.min_le_right _ _)

end LocalEnergy
open LocalEnergy

/-- Two local estimates certify the next inequality without choosing an overflow branch. -/
theorem decimal_energy_transfer (n : Nat) (hn : 0 < n)
    (same : 0 < score (pairs (digits 10 n)) (digits 10 n).length)
    (grow : 0 < score (pairs (digits 10 n)) ((digits 10 n).length + 1)) :
    9 * mirrorMass (reverseAdd n) < mirrorEnergy (reverseAdd n) := by
  obtain ⟨⟨r⟩, _⟩ := real_run n hn
  have sz := r.size
  have bit := r.bit (pairs (digits 10 n)).length
  rw [pairs_length] at sz
  have bound := score_le r
  have pos : 0 < score (pairs (digits 10 n)) (digits 10 (reverseAdd n)).length := by
    rcases (show (digits 10 (reverseAdd n)).length = (digits 10 n).length ∨
        (digits 10 (reverseAdd n)).length = (digits 10 n).length + 1 by
        rw [pairs_length] at bit
        omega) with h | h
    · rw [h]; exact same
    · rw [h]; exact grow
  unfold mirrorMass mirrorEnergy
  omega

end Continuum
