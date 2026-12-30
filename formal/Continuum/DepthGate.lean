import Continuum.FirstDepth

namespace Continuum
open RA EnergySearch FoldInverse FirstDepth Rooted

/-- A leading pair sum of one rules out a stay. Thus every failure of the
    alternating recurrence, even arbitrarily far inside, bounds depth by zero. -/
theorem decimal_outer_one (n : Nat) (pos : 0 < n)
    (one : outer (reverseAdd n) = 1) (f : Free (row (reverseAdd n))) :
    ∃ x : Nat → Nat, x 0 = 0 ∧ x (width (reverseAdd n)) = 0 ∧
      ∀ i < width (reverseAdd n), digit (row (reverseAdd n)) i = x i + x (i+1) := by
  have grow : width (reverseAdd n) = width n + 1 := by
    obtain ⟨⟨r⟩,good,sym,h⟩ := real_run n pos
    unfold width outer at *
    rw [← pairs_length (digits 10 n)]
    generalize hp : pairs (digits 10 n) = p at *
    have size := r.size
    have := r.bit p.length
    by_cases g : r.c p.length = 1
    · omega
    have a := r.col 0 h
    rw [r.init] at a
    have b := r.col (p.length-1) (by omega)
    have s := sym 0 h
    rw [Nat.sub_zero] at s
    rw [← s, show p.length-1+1 = p.length by omega] at b
    have u := (good (p.length-1) (by omega)).2 (by omega)
    rw [pair_at _ _ (by omega),Nat.sub_zero,
        show (digits 10 (reverseAdd n)).length = p.length by omega] at one
    omega
  obtain ⟨x,a,b,h⟩ := decimal_free_growth n pos (by omega) f
  rw [grow]
  exact ⟨x,a,b,fun i hi => h i (by omega)⟩

theorem decimal_1121_depth (n : Nat) (pos : 0 < n)
    (f : Free (row (reverseAdd n))) (w : 4 ≤ width (reverseAdd n))
    (one : outer (reverseAdd n) = 1)
    (a : digit (row (reverseAdd n)) 1 = 1)
    (b : digit (row (reverseAdd n)) 2 = 2) :
    2 ≤ digit (row (reverseAdd n)) 3 := by
  obtain ⟨x,z,_,h⟩ := decimal_outer_one n pos one f
  change digit (row (reverseAdd n)) 0 = 1 at one
  have a0 := h 0 (by omega)
  have a1 := h 1 (by omega)
  have a2 := h 2 (by omega)
  have a3 := h 3 (by omega)
  simp only [Nat.reduceAdd] at a0 a1 a2 a3
  omega

/-- Four unchanged widths immediately before a free row are impossible. -/
theorem decimal_late_growth (n d : Nat) (pos : 0 < n) (le : 4 ≤ d)
    (free : Free (row (decimalOrbit n d))) :
    ∃ i, i < d ∧ d ≤ i+4 ∧
      width (decimalOrbit n i) < width (decimalOrbit n (i+1)) := by
  have small : outer (decimalOrbit n d) < 10 :=
    free 0 (real_run _ (span n d pos).1).2.2.2
  have sl : slow (outer (decimalOrbit n d)) ≤ 3 := by
    unfold slow
    repeat' first | split | omega
  have join (a b : Nat) : decimalOrbit (decimalOrbit n a) b = decimalOrbit n (a+b) := by
    induction b with
    | zero => rfl
    | succ b ih => exact congrArg reverseAdd ih
  have h := span _ 4 (span n (d-4) pos).1
  dsimp only at h
  rw [join,show d-4+4=d by omega] at h
  apply Classical.byContradiction
  intro bad
  have down (i : Nat) (lo : d-4 ≤ i) (hi : i < d) :
      width (decimalOrbit n (i+1)) ≤ width (decimalOrbit n i) :=
    Nat.le_of_not_gt fun g => bad ⟨i,hi,by omega,g⟩
  have a := down (d-4) (by omega) (by omega)
  have b := down (d-4+1) (by omega) (by omega)
  have c := down (d-4+2) (by omega) (by omega)
  have e := down (d-4+3) (by omega) (by omega)
  rw [show d-4+1+1=d-4+2 by omega] at b
  rw [show d-4+2+1=d-4+3 by omega] at c
  rw [show d-4+3+1=d by omega] at e
  omega

/-- The remaining uniform exclusion is an explicit hypothesis. The older
    endpoint need not belong to 196. Every time label is shared. -/
theorem decimal_depth_suffices
    (exclude : ∀ w j n : Nat, 882 ≤ w → 2115 ≤ j+(2*w+348) →
      j+(2*w+348)+1412 ≤ 4*w → 0 < n → 4*width n+344 ≤ 2*w →
      width (decimalOrbit n (2*w+348)) = w →
      (∀ i ≤ 2*w+348, 3 ≤ j+i → phase (j+i) (decimalOrbit n i)) →
      ¬ First n (2*w+348)) :
    ∀ t, 0 < t → ¬ IsPalindrome 10 (decimalOrbit 196 t) := by
  intro t pos pal
  obtain ⟨k,h⟩ := first_of_hit t pos pal
  obtain ⟨age,_,top,_⟩ := decimal_first_depth k h
  obtain ⟨j,n,e,p,b,f,w,r⟩ := decimal_depth_cut k h
  have lo : 882 ≤ width (decimalOrbit 196 k) := by omega
  apply exclude (width (decimalOrbit 196 k)) j n lo _ _ p b w r f
  · rw [e]; exact age
  · rw [e]; exact top

end Continuum

#print axioms Continuum.decimal_growth_code
#print axioms Continuum.decimal_1121_depth
#print axioms Continuum.decimal_free_growth
#print axioms Continuum.decimal_depth_cut
#print axioms Continuum.decimal_late_growth
#print axioms Continuum.decimal_depth_suffices
