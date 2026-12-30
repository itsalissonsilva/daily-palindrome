import Continuum.WidthReturn

namespace Continuum
open RA EnergySearch FoldInverse WidthReturn

/-- The last column forces overflow, independently of the incoming carry. -/
theorem grows_of_large_outer_196 (n : Nat) (hn : 0 < n) (h : 10 ≤ outer n) :
    Grows n := by
  obtain ⟨⟨r⟩, _, sym, pos⟩ := real_run n hn
  unfold Grows width
  unfold outer at h
  rw [← pairs_length (digits 10 n)]
  generalize hp : pairs (digits 10 n) = p at *
  have size := r.size
  have bit := r.bit p.length
  have hi := r.col (p.length-1) (by omega)
  have top := r.bound (p.length-1) (by omega)
  have sy := sym 0 pos
  rw [Nat.sub_zero] at sy
  rw [← sy, show p.length-1+1 = p.length by omega] at hi
  omega

theorem grows_at_2115 : Grows (decimalOrbit 196 2115) := by
  apply grows_of_large_outer_196 _ (span 196 2115 (by decide)).1
  rw [FirstDepth.at2115.2]
  decide

/-- Conditional reduction. Membership and closure remain to be proved. -/
theorem avoidance_from_2115 (I : Nat → Nat → Prop)
    (base : I 2115 (decimalOrbit 196 2115))
    (closed : Closed I) :
    ∀ t, 0 < t → ¬ IsPalindrome 10 (decimalOrbit 196 t) := by
  intro t pt pal
  obtain ⟨d, f⟩ := FirstDepth.first_of_hit t pt pal
  have hd := (decimal_first_depth d f).1
  have safe := all_safe I closed (d-2115) 2115 _ (span 196 2115 (by decide)).1 grows_at_2115 base
  rw [shift, show 2115+(d-2115)=d by omega] at safe
  exact safe f.1

#print axioms grows_at_2115
#print axioms avoidance_from_2115
end Continuum
