import Continuum.BoxRules

namespace Continuum
open RA EnergySearch Rooted FoldInverse
open EnergyBarrier (credit identity)
namespace BoxRules

def has (x : Box) (p : Nat) := x.1 ≤ p ∧ p ≤ x.2

structure Bound (xs : List Box) (p : List Nat) : Prop where
  len : xs.length = p.length
  get : ∀ i (hi : i < p.length), has (xs[i]'(by omega)) p[i]

variable {xs : List Box} {ps : List Nat} {x c : Box} {p a : Nat}

theorem cons (h : has x p) (t : Bound xs ps) : Bound (x::xs) (p::ps) := by
  refine ⟨by simp [t.len],?_⟩
  rintro (_|i) hi
  · exact h
  · exact t.get i (by simpa using hi)

theorem peel (h : Bound (x::xs) (p::ps)) : has x p ∧ Bound xs ps := by
  refine ⟨h.get 0 (by simp),by simpa using h.len,?_⟩
  exact fun i hi => h.get (i+1) (by simpa)

theorem send (h : Bound xs ps) (b : has c a) (ok : settled xs c = true) :
    Bound (emit xs c) (addCols ps a) := by
  induction xs generalizing ps c a with
  | nil =>
    have ep : ps = [] := List.eq_nil_of_length_eq_zero h.len.symm
    subst ps
    rw [settled,decide_eq_true_eq] at ok
    have e : c.1 = a := by unfold has at b; omega
    rw [emit,addCols,e]
    split
    · exact ⟨rfl,by simp⟩
    · exact cons b ⟨rfl,by simp⟩
  | cons v vs ih =>
    cases ps with
    | nil => have := h.len; simp at this
    | cons q qs =>
      obtain ⟨u,t⟩ := peel h
      have m : has (plus v c) (q+a) := by simp only [has,plus] at u b ⊢; omega
      rw [emit,addCols]
      apply cons
      · unfold out has
        unfold has at m
        split <;> simp only <;> omega
      · apply ih t _ ok
        unfold has carry
        unfold has at m
        simp only
        omega

theorem reflect (h : Bound xs ps) : Bound (fold xs) (pairs ps) := by
  have en := h.len
  refine ⟨by simp [fold,en],?_⟩
  intro i hi
  have lt : i < ps.length := by simpa using hi
  have u := h.get i lt
  have v := h.get (ps.length-1-i) (by omega)
  simp only [fold,pairs,List.getElem_zipWith,List.getElem_reverse,en,has,plus] at *
  omega

theorem next_real {n : Nat} (hn : 0 < n) (h : Bound xs (row n))
    (ok : settled xs (0,0) = true) : Bound (next xs) (row (reverseAdd n)) := by
  rw [← advance_real _ hn]
  exact reflect (send h (show has (0,0) 0 from ⟨Nat.le_refl _,Nat.le_refl _⟩) ok)

theorem floor_cost (h : has x p) : fee x ≤ p*p+20-9*p := by
  unfold has at h
  simp only [fee]
  by_cases l : x.2 ≤ 4
  · rw [Nat.min_eq_left l,Nat.max_eq_right (by omega)]
    have e := Nat.mul_le_mul_right (x.2-p) (show x.2+p ≤ 9 by omega)
    rw [Nat.mul_sub,Nat.add_mul,Nat.add_mul,Nat.mul_comm p x.2,Nat.mul_sub] at e
    have e' := Nat.mul_le_mul_left (x.2+p) (show p ≤ x.2 by omega)
    rw [Nat.add_mul,Nat.add_mul,Nat.mul_comm p x.2] at e'
    omega
  rw [Nat.min_eq_right (by omega)]
  by_cases u : x.1 ≤ 4
  · rw [Nat.max_eq_right u]
    omega
  rw [Nat.max_eq_left (by omega)]
  have e := Nat.mul_le_mul_right (p-x.1) (show 9 ≤ p+x.1 by omega)
  rw [Nat.mul_sub,Nat.mul_sub,Nat.add_mul,Nat.add_mul,Nat.mul_comm x.1 p] at e
  have e' := Nat.mul_le_mul_left (p+x.1) (show x.1 ≤ p by omega)
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_comm x.1 p] at e'
  omega

theorem lower (h : Bound xs ps) : floorCredit xs ≤ credit ps := by
  induction xs generalizing ps with
  | nil => exact Nat.zero_le _
  | cons v vs ih =>
    cases ps with
    | nil => have := h.len; simp at this
    | cons q qs =>
      obtain ⟨u,t⟩ := peel h
      exact Nat.add_le_add (floor_cost u) (ih t)

theorem safe {n : Nat} (h : Bound xs (row n)) (ok : paid xs = true) :
    9*mirrorMass n < mirrorEnergy n := by
  have := h.len
  have := lower h
  have := identity (row n)
  rw [paid,decide_eq_true_eq] at ok
  change 9*(row n).sum < ((row n).map fun v => v*v).sum
  omega

end BoxRules
open BoxRules

theorem decimal_box_pass {n d : Nat} {xs : List Box} (pos : 0 < n)
    (h : Bound xs (row n)) (ok : pass d xs = true) (k : Nat) (le : k ≤ d) :
    9*mirrorMass (decimalOrbit n k) < mirrorEnergy (decimalOrbit n k) := by
  induction d generalizing n xs k with
  | zero =>
    rw [show k = 0 by omega]
    exact safe h ok
  | succ d ih =>
    rw [pass,Bool.and_eq_true,Bool.and_eq_true] at ok
    cases k with
    | zero => exact safe h ok.1.1
    | succ k =>
      rw [← WindowCheck.succOrbit]
      exact ih (by unfold reverseAdd; omega) (next_real pos h ok.1.2) ok.2 k (by omega)

end Continuum
