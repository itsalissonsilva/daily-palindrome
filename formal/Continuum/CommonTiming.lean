import Continuum.FactorDepth
namespace Continuum
open RA EnergySearch FoldInverse
namespace FactorDepth

def timing : Nat → List Nat → Bool
  | 0, w => possibleG w
  | k+1, w => (parentsS w).any (timing k)

def Allows (n k : Nat) :=
  ∀ (i : Nat) (w : List Nat), i+w.length < width n →
    At (row n) i w → timing k w = true

theorem common (n d : Nat) (pos : 0 < n) (grew : width n < width (decimalOrbit n d)) :
    ∃ k < d, Allows (decimalOrbit n d) k := by
  induction d with
  | zero => rw [decimalOrbit] at grew; omega
  | succ d ih =>
    rw [decimalOrbit] at grew ⊢
    have pn := (span n d pos).1
    obtain ⟨g,le,e⟩ := DepthFamily.delta _ pn
    by_cases h : width (reverseAdd (decimalOrbit n d)) = width (decimalOrbit n d)
    · obtain ⟨k,lt,prev⟩ := ih (by omega)
      refine ⟨k+1,by omega,?_⟩
      intro i w fit a
      obtain ⟨u,mem,len,b⟩ := unchanged _ pn h i w (by omega) a
      rw [timing]
      exact List.any_eq_true.mpr ⟨u,mem,prev i u (by omega) b⟩
    · refine ⟨0,by omega,?_⟩
      intro i w fit a
      exact growth pn (by omega) i w (by omega) a

def leftWord : List Nat := [8,8,4,7,8,3,6,6,2,5,9,8]
def rightWord : List Nat := [1,7,3,7,3,3]

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 131072 in
theorem incompatible : ∀ i : Fin 4,
    timing i.val leftWord = decide (i.val < 2) ∧
    timing i.val rightWord = decide (2 ≤ i.val) := by decide +kernel

end FactorDepth
open FactorDepth

/-- All factors must agree on a single timing for the last growth. -/
theorem decimal_common_timing (n : Nat) (pos : 0 < n)
    (f : Free (row (decimalOrbit n 4))) :
    ∃ k < 4, Allows (decimalOrbit n 4) k := by
  have e := (span n 4 pos).2.2
  have small : outer (decimalOrbit n 4) < 10 :=
    f 0 (real_run _ (span n 4 pos).1).2.2.2
  have sl : slow (outer (decimalOrbit n 4)) ≤ 3 := by
    unfold slow
    repeat' first | split | omega
  exact common n 4 pos (by omega)

theorem decimal_incompatible_factors (n : Nat) (pos : 0 < n)
    (f : Free (row (decimalOrbit n 4))) (i j : Nat)
    (l : i+leftWord.length < width (decimalOrbit n 4))
    (r : j+rightWord.length < width (decimalOrbit n 4))
    (a : At (row (decimalOrbit n 4)) i leftWord)
    (b : At (row (decimalOrbit n 4)) j rightWord) : False := by
  obtain ⟨k,h,v⟩ := decimal_common_timing n pos f
  have x := v _ _ l a
  have y := v _ _ r b
  have u := incompatible ⟨k,h⟩
  rw [u.1,decide_eq_true_eq] at x
  rw [u.2,decide_eq_true_eq] at y
  omega

theorem decimal_even_flat_196 (t : Nat) (even : width (decimalOrbit 196 t) % 2 = 0) :
    ¬ Flat.Target (decimalOrbit 196 t) := by
  by_cases h : t < 5
  · have e : ∀ i : Fin 5, outer (decimalOrbit 196 i.val) ≠ 1 := by decide +kernel
    exact fun bad => e ⟨t,h⟩ bad.1
  have e := decimal_even_flat_depth _ (span 196 (t-5) (by decide)).1
  rw [shift,show t-5+5=t by omega] at e
  exact e even

end Continuum

#print axioms Continuum.decimal_common_timing
#print axioms Continuum.decimal_incompatible_factors
#print axioms Continuum.decimal_even_flat_196
