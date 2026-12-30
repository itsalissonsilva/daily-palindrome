import Continuum.DepthFamily

namespace Continuum
open RA FoldInverse EnergySearch GrowthCode
namespace Flat

def Target (n : Nat) : Prop :=
  outer n = 1 ∧ ∀ i, 0 < i → i+1 < width n → digit (row n) i = 2

theorem lift (n : Nat) (hn : 0 < n) (h : Target (reverseAdd n)) :
    width (reverseAdd n) = width n + 1 ∧ outer n = 10 ∧
    ∀ i < width n, digit (row n) i = 1 ∨ digit (row n) i = 10 := by
  obtain ⟨⟨r⟩,good,sym,pos⟩ := real_run n hn
  obtain ⟨one,two⟩ := h
  unfold outer width row at *
  rw [← pairs_length (digits 10 n)]
  generalize hp : pairs (digits 10 n) = p at *
  generalize hy : digits 10 (reverseAdd n) = y at *
  have size := r.size
  have := r.bit p.length
  have lo := r.col 0 pos
  rw [r.init] at lo
  have hi := r.col (p.length-1) (by omega)
  have s := sym 0 pos
  rw [Nat.sub_zero] at s
  rw [← s,show p.length-1+1 = p.length by omega] at hi
  have u := (good (p.length-1) (by omega)).2 (by omega)
  have v := good 0 pos
  rw [pair_at _ _ (by omega),Nat.sub_zero] at one
  have g : r.c p.length = 1 := by
    by_cases a : r.c p.length = 1
    · exact a
    rw [show y.length = p.length by omega] at one
    omega
  rw [show y.length-1 = p.length by omega,r.last] at one
  have f := r.bit 1
  refine ⟨by omega,by omega,?_⟩
  have z (i : Nat) (lt : i < p.length) : code r (i+1) = 2 := by
    induction i with
    | zero =>
      have hh := r.bit (0+1)
      rw [code,Nat.sub_zero]
      omega
    | succ j ih =>
      have b := read r good sym g (j+1) lt
      rw [two _ (by omega) (by omega),ih (by omega)] at b
      unfold swapEdge at b
      split at b <;> try split at b
      all_goals omega
  intro i lt
  have a := z i lt
  have b := r.bit (i+1)
  have c := r.bit (p.length-i)
  have d := r.col i lt
  have e := r.bound i lt
  have f' := r.bit i
  rw [code] at a
  omega

/-- In an odd growth image the central pair equals twice the middle code
    symbol, in unshifted notation. -/
theorem middle (n m : Nat) (pos : 0 < n) (fit : width n = 2*m)
    (growth : width (reverseAdd n) = 2*m+1) :
    ∃ x : Nat → Nat, x 0 = 1 ∧ x m ≥ 1 ∧ x m ≤ 10 ∧
      digit (row (reverseAdd n)) m + 2 = 2*x m ∧
      ∀ i < m, x (i+1) ≤ 11 ∧
        digit (row (reverseAdd n)) i + 2 = x i + swapEdge (x (i+1)) := by
  obtain ⟨⟨r⟩,good,sym,h⟩ := real_run n pos
  unfold width row at *
  rw [← pairs_length (digits 10 n)] at fit
  generalize hp : pairs (digits 10 n) = p at *
  generalize hy : digits 10 (reverseAdd n) = y at *
  have := r.size
  have a := (cell r good sym (m-1) (by omega)).2.2.1
  rw [show m-1+1=m by omega,show p.length-1-(m-1)=m by omega] at a
  have := r.bound m (by omega)
  refine ⟨code r,rfl,by omega,by omega,?_,?_⟩
  · rw [pair_at _ _ (by omega),show y.length-1-m=m by omega]; omega
  · exact fun i hi => ⟨(cell r good sym i (by omega)).1,read r good sym (by omega) i (by omega)⟩

end Flat

theorem decimal_flat_parent (n : Nat) (hn : 0 < n) (h : Flat.Target (reverseAdd n)) :
    width (reverseAdd n) = width n + 1 ∧ outer n = 10 ∧
    ∀ i < width n, digit (row n) i = 1 ∨ digit (row n) i = 10 :=
  Flat.lift n hn h

end Continuum
