import Continuum.SharedHistory

namespace Continuum
open RA EnergySearch FoldInverse
namespace WidthReturn

/-- In units-first column order append each outgoing bit on the right. -/
def roll : List Nat → Nat → Nat → Nat
  | [], _, t => t
  | u::p, a, t => roll p ((u+a)/10) (10*t+(u+a)/10)

def dec : Nat → Nat → Nat
  | n, 0 => n%10
  | n, i+1 => dec (n/10) i

def Below (n b : Nat) := ∀ i, dec n i < b

theorem zeroBelow (b : Nat) (h : 0 < b) : Below 0 b := by
  intro i
  induction i with
  | zero => exact h
  | succ i ih => exact ih

theorem binary (p : List Nat) (a t : Nat) (good : Good p) (ha : a ≤ 1)
    (ht : Below t 2) : Below (roll p a t) 2 := by
  induction p generalizing a t with
  | nil => exact ht
  | cons u p ih =>
    have small := (good 0 (by simp)).1
    simp only [digit_zero] at small
    rw [roll]
    apply ih
    · intro i hi
      simpa using good (i+1) (by simp [hi])
    · omega
    · rintro (_|i)
      · rw [dec]; omega
      · rw [dec,show (10*t+(u+a)/10)/10 = t by omega]
        exact ht i

theorem zeroRoll (p : List Nat) (t : Nat) : roll p 0 t = 0 ↔ t = 0 ∧ Free p := by
  have lower (q : List Nat) (a v : Nat) : v ≤ roll q a v := by
    induction q generalizing a v with
    | nil => exact Nat.le_refl _
    | cons u q ih =>
      rw [roll]
      exact Nat.le_trans (by omega) (ih _ _)
  induction p generalizing t with
  | nil => simp [roll,Free]
  | cons u p ih =>
    have h : Free (u::p) ↔ u < 10 ∧ Free p := by
      constructor
      · intro f
        exact ⟨f 0 (by simp),fun i hi => f (i+1) (by simp [hi])⟩
      · rintro ⟨a,b⟩ (_|i) hi
        · exact a
        · exact b i (by simpa using hi)
    rw [h,roll,Nat.add_zero]
    by_cases e : u < 10
    · simp [Nat.div_eq_of_lt e,e,ih]
      intro; omega
    · have := lower p (u/10) (10*t+u/10)
      omega

theorem reverse_cons (l : List Nat) (d : Nat) :
    val (d::l).reverse = 10^l.length*d + val l.reverse := by
  have e := horner l.reverse d
  have f := horner (d::l).reverse 0
  simp only [List.reverse_reverse, List.length_reverse, Nat.mul_zero, Nat.zero_add,
    List.foldl_cons] at e f
  exact f.symm.trans e

/-- Evaluating the normalization in the opposite direction costs 99 per bit.
    The leading bit of a growing result is included. -/
theorem reverse_cost (p : List Nat) (a t g : Nat) (ha : a ≤ 1)
    (good : Good p) (size : (addCols p a).length = p.length + g) :
    10 * val (addCols p a).reverse + 99 * 10^g * roll p a t =
      10^g * (10 * val p.reverse + 10^p.length*(a+99*t)) := by
  induction p generalizing a t with
  | nil =>
    rcases (show a = 0 ∨ a = 1 by omega) with rfl|rfl <;>
      simp [addCols] at size <;> subst g <;> simp [roll,addCols,val] <;> omega
  | cons u p ih =>
    have small := (good 0 (by simp)).1
    simp only [digit_zero] at small
    have good' : Good p := fun i hi => by simpa using good (i+1) (by simp [hi])
    rw [addCols,List.length_cons,List.length_cons,Nat.succ_add] at size
    have sz := Nat.succ.inj size
    have e := ih ((u+a)/10) (10*t+(u+a)/10) (by omega) good' sz
    rw [roll,addCols,reverse_cons,reverse_cons,sz,List.length_cons,Nat.mul_add,
      Nat.add_assoc,e,Nat.pow_add,Nat.pow_succ]
    have h : 10*((u+a)%10)+((u+a)/10+99*(10*t+(u+a)/10)) =
        10*u+10*(a+99*t) := by omega
    have f := congrArg (fun v => 10^g * (10^p.length * v)) h
    simp only [Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] at f ⊢
    omega

def bits (n : Nat) := roll (row n) 0 0

theorem cost (n : Nat) (pos : 0 < n) (g : Nat) (size : width (reverseAdd n) = width n+g) :
    10*decimalReverse (reverseAdd n) + 99*10^g*bits n = 10^g*(10*reverseAdd n) ∧
    Below (bits n) 2 ∧ (bits n = 0 ↔ Free (row n)) := by
  obtain ⟨_,good,sym,_⟩ := real_run n pos
  have eq : digits 10 (reverseAdd n) = addCols (row n) 0 := by
    have hr : reverseAdd n ≠ 0 := by unfold reverseAdd; omega
    have hc := canonical _ (run _ 0 good (by omega)).valid (reverseAdd n+1)
      (by rw [decimal_mirror_add_correct]; omega)
    rw [decimal_mirror_add_correct] at hc
    simpa [digits,hr,row] using hc
  have hv : val (row n) = reverseAdd n := by
    have h := decimal_mirror_add_correct n
    rwa [add_val,Nat.add_zero] at h
  have e := reverse_cost (row n) 0 0 g (by decide) good (by
    unfold width at size
    rw [←eq]; unfold row; rw [pairs_length]; exact size)
  have rev : decimalReverse (reverseAdd n) = val (addCols (row n) 0).reverse := by
    have h := horner (digits 10 (reverseAdd n)).reverse 0
    simp only [List.reverse_reverse,Nat.mul_zero,Nat.zero_add] at h
    unfold decimalReverse
    rw [h,eq]
  have revp : (row n).reverse = row n := ((symmetric_iff _).mpr sym).symm
  rw [revp,hv] at e
  refine ⟨?_,binary _ _ _ good (by decide) (zeroBelow 2 (by decide)),?_⟩
  · rw [rev]; simpa [bits] using e
  · simp [bits,zeroRoll]

theorem stay (n : Nat) (pos : 0 < n) (size : width (reverseAdd n) = width n) :
    10*reverseAdd (reverseAdd n) + 99*bits n = 20*reverseAdd n ∧
    Below (bits n) 2 ∧ (bits n = 0 ↔ Free (row n)) := by
  obtain ⟨a,b⟩ := cost n pos 0 size
  simp only [Nat.pow_zero,Nat.mul_one,Nat.one_mul] at a
  exact ⟨by change 10*(reverseAdd n+decimalReverse (reverseAdd n)) + _ = _; omega,b⟩

end WidthReturn
open WidthReturn

theorem decimal_reverse_cost (n : Nat) (pos : 0 < n) :
    let g := width (reverseAdd n) - width n
    10*decimalReverse (reverseAdd n) + 99*10^g*bits n = 10^g*(10*reverseAdd n) ∧
    Below (bits n) 2 ∧ (bits n = 0 ↔ Free (row n)) := by
  obtain ⟨g,_,e⟩ := DepthFamily.delta _ pos
  exact cost n pos _ (by omega)

end Continuum

#print axioms Continuum.decimal_reverse_cost
