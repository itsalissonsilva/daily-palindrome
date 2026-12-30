import Continuum.Windows

namespace Continuum
open EnergyBarrier EnergySearch Inherit Deficit Endpoint Trail Renewal Windows

namespace Adaptive

/-- Does some paying prefix fit the full path budget? -/
def funded (t d : Nat) : Prop :=
  ∃ k : Nat, cap t d < credit ((FoldInverse.row (state t)).take k) ∧
    k + width (state (t-d)) + d + counted (t-d) d ≤ rad (t-d) + width (state t)

theorem exact (t d : Nat) (le : d ≤ t) : paid t d ↔ funded t d := by
  have h := List.prefix_iff_eq_take.mp (fits t d le).1
  have len := Trail.length (t-d) d
  rw [Nat.sub_add_cancel le] at len
  unfold paid seen
  constructor
  · intro ok
    have pos : 0 < (ray (t-d) d).length := by
      cases eq : ray (t-d) d with
      | nil => rw [eq,credit] at ok; omega
      | cons => simp
    refine ⟨(ray (t-d) d).length,?_,by omega⟩
    rwa [← h]
  · rintro ⟨k,ok,hk⟩
    have bound : k ≤ (ray (t-d) d).length := by omega
    have eq := congrArg (List.take k) h
    rw [List.take_take,Nat.min_eq_left bound] at eq
    rw [← eq] at ok
    exact Nat.lt_of_lt_of_le ok (credit_le (List.take_prefix _ _))

end Adaptive
open Adaptive

/-- One witness clears every shorter lag. There is no fixed nine cutoff. -/
theorem decimal_adaptive_window {t d : Nat} (le : d ≤ t) :
    funded t d ↔ ∀ e ≤ d, paid t e :=
  ⟨fun h _ bound => earlier ((Adaptive.exact t d le).mpr h) le bound,
    fun h => (Adaptive.exact t d le).mp (h d (Nat.le_refl _))⟩

theorem decimal_adaptive_charge (j t : Nat) :
    charges j t ↔ j < t ∧ t-j ≤ needed t ∧ ¬funded t (t-j) := by
  rw [charges,Adaptive.exact _ _ (by omega)]

end Continuum
