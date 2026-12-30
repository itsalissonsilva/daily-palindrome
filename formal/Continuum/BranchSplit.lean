import Continuum.Settlement

namespace Continuum.BranchSplit
open RA EnergySearch FoldInverse WidthReturn Settlement

/-- Cut k includes the first k sums in units-first order. -/
def Covered (x k : Nat) : Prop :=
  ∃ i, i < k ∧ i < (row x).length ∧ 10 ≤ digit (row x) i

def Tail (n k : Nat) : Prop :=
  ∃ a, ∀ t, a ≤ t → Covered (decimalOrbit n t) k

def ClearLate (n k : Nat) : Prop :=
  ∀ a, ∃ t, a ≤ t ∧ ¬ Covered (decimalOrbit n t) k

def Middle (n k : Nat) : Prop :=
  3 ≤ k ∧ Tail n k ∧ ClearLate n (k-1)

def Far (n : Nat) : Prop := ∀ k, ClearLate n k

theorem covered_iff_carry (x k : Nat) {y : List Nat} (r : Run (row x) y 0) :
    Covered x k ↔ ∃ i, i < k ∧ i < (row x).length ∧ r.c (i+1) = 1 := by
  constructor
  · rintro ⟨i,small,fit,high⟩
    refine ⟨i,small,fit,?_⟩
    have := r.col i fit
    have := r.bound i fit
    have := r.bit (i+1)
    omega
  · rintro ⟨i,small,fit,carry⟩
    apply Classical.byContradiction
    intro no
    have zero (j : Nat) (le : j ≤ i+1) : r.c j = 0 := by
      induction j with
      | zero => exact r.init
      | succ j ih =>
        have hj : j < (row x).length := by omega
        have low : digit (row x) j < 10 :=
          Nat.lt_of_not_ge fun h => no ⟨j,by omega,hj,h⟩
        have := ih (by omega)
        have := r.col j hj
        omega
    have := zero (i+1) (Nat.le_refl _)
    omega

theorem folded (x : Nat) (p : 0 < x) :
    ¬ Covered x (((row x).length+1)/2) ↔ Free (row x) := by
  constructor
  · intro no i hi
    obtain ⟨_,_,sym,_⟩ := real_run x p
    change Sym (row x) at sym
    apply Nat.lt_of_not_ge
    intro large
    by_cases h : i < ((row x).length+1)/2
    · exact no ⟨i,h,hi,large⟩
    · rw [sym i hi] at large
      exact no ⟨(row x).length-1-i, by omega, by omega, large⟩
  · rintro free ⟨i,_,hi,big⟩
    exact Nat.not_le_of_gt (free i hi) big

theorem clear_iff (n k : Nat) : ClearLate n k ↔ ¬ Tail n k := by
  constructor
  · rintro clear ⟨a,h⟩
    obtain ⟨t,atime,miss⟩ := clear a
    exact miss (h t atime)
  · intro no a
    apply Classical.byContradiction
    intro none
    exact no ⟨a,fun t ht => Classical.byContradiction fun miss => none ⟨t,ht,miss⟩⟩

theorem widen {n j k : Nat} (le : j ≤ k) (h : Tail n j) : Tail n k := by
  obtain ⟨a,h⟩ := h
  refine ⟨a,?_⟩
  intro t ht
  obtain ⟨i,small,fit,big⟩ := h t ht
  exact ⟨i,by omega,fit,big⟩

theorem split (n : Nat) : Tail n 2 ∨ (∃ k, Middle n k) ∨ Far n := by
  by_cases b : ∃ k, Tail n k
  · obtain ⟨k,h⟩ := b
    suffices Tail n 2 ∨ ∃ j, Middle n j from this.imp_right Or.inl
    induction k with
    | zero => exact .inl (widen (by decide) h)
    | succ k ih =>
      by_cases small : k+1 ≤ 2
      · exact .inl (widen small h)
      by_cases e : Tail n k
      · exact ih e
      exact .inr ⟨k+1,by omega,h,(clear_iff n k).mpr e⟩
  · exact .inr (.inr fun k => (clear_iff n k).mpr fun e => b ⟨k,e⟩)

theorem tail_witness {n k : Nat} (pos : 0 < n) (h : Tail n k) :
    ∃ a, Avoids (decimalOrbit n a) := by
  obtain ⟨a,h⟩ := h
  refine ⟨a,(avoids_iff _ (span n a pos).1).mpr ?_⟩
  intro i
  rw [join]
  obtain ⟨j,_,fit,big⟩ := h (a+i) (by omega)
  exact fun f => Nat.not_le_of_gt (f j fit) big

/-- The far case still requires a single time clearing the current folded width. -/
theorem termination_cases :
    (∀ n, 0 < n → ∃ t, 0 < t ∧ IsPalindrome 10 (decimalOrbit n t)) ↔
    (∀ n, 0 < n → ¬ Tail n 2) ∧
    (∀ n k, 0 < n → ¬ Middle n k) ∧
    (∀ n, 0 < n → Far n → ∃ t, ¬ Covered (decimalOrbit n t)
      (((row (decimalOrbit n t)).length+1)/2)) := by
  constructor
  · intro hits
    have no (n k : Nat) (p : 0 < n) (h : Tail n k) : False := by
      obtain ⟨a,s⟩ := tail_witness p h
      obtain ⟨t,ht,pal⟩ := hits _ (span n a p).1
      exact s t ht pal
    refine ⟨fun n => no n 2,fun n k p h => no n k p h.2.1,?_⟩
    intro n p _
    obtain ⟨t,_,f⟩ := termination_iff.mp hits n p 0
    exact ⟨t,(folded _ (span n t p).1).mpr f⟩
  · rintro ⟨near,middle,far⟩ n p
    rcases split n with h | ⟨k,h⟩ | h
    · exact False.elim (near n p h)
    · exact False.elim (middle n k p h)
    obtain ⟨t,miss⟩ := far n p h
    have q := (span n t p).1
    exact ⟨t+1,by omega,(decimal_palindrome_criterion _ q).mpr (.inl ((folded _ q).mp miss))⟩

end Continuum.BranchSplit

#print axioms Continuum.BranchSplit.covered_iff_carry
#print axioms Continuum.BranchSplit.folded
#print axioms Continuum.BranchSplit.split
#print axioms Continuum.BranchSplit.tail_witness
#print axioms Continuum.BranchSplit.termination_cases
