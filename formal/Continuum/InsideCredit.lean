import Continuum.Bands
import Continuum.Compensation

namespace Continuum
open RA EnergySearch FoldInverse Inherit Residual Bands
open EnergyBarrier (credit identity)
namespace InsideCredit

def middle (p : List Nat) (b : Nat) := (p.drop b).take (p.length-b-b)
def known (p : List Nat) (a b : Nat) := 2*credit (p.take a) + credit (middle p b)
def estimate (p : List Nat) (a b : Nat) := 2*credit (p.take a) + score (middle p b)

theorem concat (l r : List Nat) : credit (l++r) = credit l + credit r := by
  induction l with
  | nil => simp [credit]
  | cons a l ih => simp [credit,ih,Nat.add_assoc]

theorem reflCost (l : List Nat) : credit l.reverse = credit l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [concat,credit,ih,Nat.add_comm]

theorem split (p : List Nat) (sym : p = p.reverse) (b : Nat) (fit : b+b ≤ p.length) :
    credit p = 2*credit (p.take b)+credit (middle p b) := by
  have endeq : p.drop (p.length-b) = (p.take b).reverse := by
    rw [List.reverse_take]
    exact congrArg (List.drop (p.length-b)) sym
  have base := congrArg credit (List.take_append_drop b p)
  have rest := congrArg credit (List.take_append_drop (p.length-b-b) (p.drop b))
  rw [concat] at base
  rw [concat,List.drop_drop,show b+(p.length-b-b) = p.length-b by omega,endeq,reflCost] at rest
  unfold middle
  omega

theorem pay_le {p : List Nat} (sym : p = p.reverse) {a b : Nat}
    (order : a ≤ b) (fit : b+b ≤ p.length) : known p a b ≤ credit p := by
  have inc := credit_le (List.take_prefix a (p.take b))
  rw [List.take_take,Nat.min_eq_left order] at inc
  rw [split p sym b fit]
  unfold known
  omega

theorem estimate_le (n b a : Nat) (pos : 0 < n) :
    estimate (row n) a b ≤ known (row n) a b := by
  have good : Good (row n) := (real_run _ pos).2.1
  have bound : bounded (middle (row n) b) := by
    intro i hi
    have lt : b+i < (row n).length := by
      simp only [middle,List.length_take,List.length_drop] at hi
      omega
    rw [get _ _ hi]
    simp only [middle,List.getElem_take,List.getElem_drop]
    rw [← get _ _ lt]
    exact (good _ lt).1
  exact Nat.add_le_add_left (decompose _ bound).2 _

theorem shared {p q : List Nat} {a b : Nat} (h : Agree p q a b) :
    known p a b = known q a b := by
  have len := h.len
  have left : p.take a = q.take a := by
    apply List.ext_getElem (by simp [len])
    intro i hi hj
    have lt : i < p.length ∧ i < a := by simp only [List.length_take] at hi; omega
    rw [List.getElem_take,List.getElem_take,← get _ _ lt.1,← get q i (by omega)]
    exact h.eq _ lt.1 (.inl lt.2)
  have center : middle p b = middle q b := by
    apply List.ext_getElem (by simp [middle,len])
    intro i hi hj
    have lt : b+i+b < p.length := by
      simp only [middle,List.length_take,List.length_drop] at hi
      omega
    simp only [middle,List.getElem_take,List.getElem_drop]
    rw [← get p (b+i) (by omega),← get q (b+i) (by omega)]
    exact h.eq _ (by omega) (by unfold kept; omega)
  rw [known,known,left,center]

end InsideCredit
open InsideCredit

/-- Even at odd width the middle is counted once. The reference completion
    fixes no columns in the omitted bands. -/
theorem decimal_inner_payment {n m a b : Nat} (pm : 0 < m)
    (same : Agree (row n) (row m) a b) (order : a ≤ b) (fit : b+b ≤ (row n).length)
    (pay : 20*(row n).length < known (row n) a b) :
    9*mirrorMass m < mirrorEnergy m := by
  have sym : row m = (row m).reverse :=
    (symmetric_iff _).mpr (real_run _ pm).2.2.1
  rw [shared same,same.len] at pay
  rw [same.len] at fit
  have h := pay_le sym order fit
  have e := identity (row m)
  change 9*(row m).sum < ((row m).map fun q => q*q).sum
  omega

end Continuum
