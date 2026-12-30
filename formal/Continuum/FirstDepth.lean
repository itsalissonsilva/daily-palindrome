import Continuum.BoxRenewal
import Continuum.GrowthCode

namespace Continuum
open RA FoldInverse EnergySearch BoxRules BoxRenewal Rooted
namespace FirstDepth

def First (n t : Nat) : Prop :=
  Free (row (decimalOrbit n t)) ∧ ∀ j < t, ¬ Free (row (decimalOrbit n j))

set_option maxRecDepth 262144 in
set_option maxHeartbeats 260000000 in
private theorem checkpoint :
    (after 115 initial).length = 882 ∧ (after 115 initial)[0]? = some (12,12) := by
  decide +kernel

theorem at2115 : width (decimalOrbit 196 2115) = 882 ∧ outer (decimalOrbit 196 2115) = 12 := by
  have pos := (span 196 2000 (by decide)).1
  have b := reach pos (starts pos ⟨rfl,fun _ _ _ => rfl⟩) all115 (Nat.le_refl 115)
  rw [shift,show 2000+115 = 2115 by decide] at b
  have size := b.len.symm.trans checkpoint.1
  have fit : 0 < (row (decimalOrbit 196 2115)).length := by omega
  have c := b.get 0 fit
  have e := checkpoint.2
  rw [List.getElem?_eq_getElem (by have := b.len; omega),Option.some.injEq] at e
  rw [e] at c
  change 12 ≤ _ ∧ _ ≤ 12 at c
  constructor
  · exact (pairs_length (digits 10 (decimalOrbit 196 2115))).symm.trans size
  · change digit (row (decimalOrbit 196 2115)) 0 = 12
    rw [get _ _ fit]
    omega

theorem band (t : Nat) (ht : 2115 ≤ t) :
    let n := decimalOrbit 196 t
    2 * width n + 348 ≤ t ∧ t + 1412 ≤ 4 * width n := by
  have h := span _ (t-2115) (span 196 2115 (by decide)).1
  dsimp only at h ⊢
  rw [shift, show 2115+(t-2115) = t by omega, at2115.1, at2115.2] at h
  have := bounds (outer (decimalOrbit 196 t))
  have f : fast 12 = 0 := rfl
  have s : slow 12 = 3 := rfl
  omega

theorem special (n : Nat) (pos : 0 < n) (sp : Special (row n)) :
    Free (row (reverseAdd n)) := by
  obtain ⟨⟨r⟩,_⟩ := real_run n pos
  have small (i : Nat) (hi : i < (digits 10 (reverseAdd n)).length) :
      digit (digits 10 (reverseAdd n)) i ≤ 2 := by
    let p := pairs (digits 10 n)
    by_cases h : i < p.length
    · have := r.col i h
      have := r.bit i
      have := r.bit (i+1)
      have := r.bound i h
      rcases sp i h with a|a <;> unfold p at * <;> unfold row at * <;> omega
    · have sz := r.size
      have bit := r.bit p.length
      have eq : i = p.length := by unfold p at *; unfold row at sp; omega
      rw [eq,r.last]
      exact Nat.le_trans bit (by decide)
  unfold Free row
  rw [pairs_length]
  intro i hi
  rw [pair_at _ _ hi]
  exact Nat.lt_of_le_of_lt (Nat.add_le_add (small _ hi) (small _ (by omega))) (by decide)

theorem first_of_hit (k : Nat) (pos : 0 < k) (pal : IsPalindrome 10 (decimalOrbit 196 k)) :
    ∃ t, First 196 t := by
  have shorten (i : Nat) (hit : Free (row (decimalOrbit 196 i))) : ∃ t, First 196 t := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases e : ∃ j < i, Free (row (decimalOrbit 196 j))
      · obtain ⟨j,hj,h⟩ := e
        exact ih j hj h
      · exact ⟨i,hit,fun j hj h => e ⟨j,hj,h⟩⟩
  cases k with
  | zero => omega
  | succ i =>
    have p := (span 196 i (by decide)).1
    rcases (decimal_palindrome_criterion _ p).mp pal with a|a
    · exact shorten i a
    · exact shorten (i+1) (special _ p a)

end FirstDepth
open FirstDepth

theorem decimal_first_depth (t : Nat) (hit : First 196 t) :
    let n := decimalOrbit 196 t
    2115 ≤ t ∧ 2*width n + 348 ≤ t ∧ t + 1412 ≤ 4*width n ∧ phase t n := by
  have age : 2115 ≤ t := by
    apply Nat.le_of_not_gt
    intro h
    exact decimal_box_base.2 (t+1) (by omega) (by omega)
      ((decimal_palindrome_criterion _ (span 196 t (by decide)).1).mpr (.inl hit.1))
  have res := decimal_orbit_residues t
  exact ⟨age,(band t age).1,(band t age).2,res.1,res.2 (by omega)⟩

/-- A first failure has a suffix of exactly 2W+348 steps. The older
    endpoint of that suffix is at least 86 digits below half width. -/
theorem decimal_depth_cut (t : Nat) (hit : First 196 t) :
    let w := width (decimalOrbit 196 t)
    ∃ j n, j + (2*w+348) = t ∧ 0 < n ∧ 4*width n + 344 ≤ 2*w ∧
      First n (2*w+348) ∧ width (decimalOrbit n (2*w+348)) = w ∧
      (∀ i ≤ 2*w+348, 3 ≤ j+i → phase (j+i) (decimalOrbit n i)) := by
  let w := width (decimalOrbit 196 t)
  let d := 2*w+348
  have le : d ≤ t := (decimal_first_depth t hit).2.1
  let j := t-d
  have e : j+d = t := by unfold j; omega
  have pos := (span 196 j (by decide)).1
  have h := span _ d pos
  dsimp only at h
  rw [shift,e] at h
  have := bounds (outer (decimalOrbit 196 t))
  have hw : 4*width (decimalOrbit 196 j) + 344 ≤ 2*w := by unfold d w at *; omega
  refine ⟨j,_,e,pos,hw,⟨?_,?_⟩,?_,?_⟩
  · rw [shift,show j+(2*w+348) = t from e]; exact hit.1
  · intro i hi
    rw [shift]
    exact hit.2 _ (by change i < d at hi; omega)
  · rw [shift,show j+(2*w+348) = t from e]
  · intro i _ hi
    rw [shift]
    have a := decimal_orbit_residues (j+i)
    exact ⟨a.1,a.2 hi⟩

end Continuum
