import Continuum.BoxTransport
namespace Continuum
open RA Bands FoldInverse EnergySearch BoxRules

/-- The retained set can be disconnected. All other sums may range over 0..18. -/
theorem decimal_arbitrary_mask (retain : Nat → Bool) (offset : Nat) (p q : List Nat)
    (len : p.length = q.length) (limit : ∀ i < q.length, digit q i ≤ 18)
    (shared : ∀ i < q.length, retain (offset+i) = true → digit p i = digit q i) :
    Bound (mask retain offset p) q := by
  induction p generalizing offset q with
  | nil =>
    have := List.eq_nil_of_length_eq_zero len.symm
    subst q
    exact ⟨rfl, by simp⟩
  | cons a p ih =>
    cases q with
    | nil => simp at len
    | cons b q =>
      rw [mask]
      apply BoxRules.cons
      · split
        · rename_i h
          have e : a = b := shared 0 (by simp) (by simpa using h)
          simp [has,e]
        · have e : b ≤ 18 := limit 0 (by simp)
          simp [has,e]
      apply ih (offset+1) q (by simpa using len)
      · exact fun i hi => limit (i+1) (by simpa using hi)
      intro i hi r
      exact shared (i+1) (by simpa using hi) (by rw [show offset+(i+1) = offset+1+i by omega]; exact r)

namespace BoxRules

set_option maxRecDepth 32768 in
theorem starts {m : Nat} (pm : 0 < m)
    (h : Agree (row (decimalOrbit 196 2000)) (row m) 208 250) :
    Bound initial (row m) := by
  rw [← WindowCheck.connected] at h
  have size : (row WindowCheck.refSeed).length = 834 := by
    set_option maxRecDepth 32768 in decide +kernel
  refine decimal_arbitrary_mask keep 0 _ _ h.len ?_ ?_
  · exact fun i hi => ((real_run _ pm).2.1 i hi).1
  intro i hi ok
  simp only [keep,Nat.zero_add,decide_eq_true_eq] at ok
  have e := h.len
  exact h.eq _ (by omega) (by unfold kept; omega)

end BoxRules
end Continuum
