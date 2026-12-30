import Continuum.Deficit
import Continuum.Rooted

namespace Continuum
open RA EnergySearch EnergyBarrier Inherit Renewal Deficit
namespace Endpoint

/-- Cap slack at a delay follows from growth alone, with no sign assumption. -/
theorem growth_floor (t d : Nat) (le : d ≤ t) :
    10*width (state t) + 5*d ≤ cap t d + 15 := by
  have a := (span _ d (span 196 (t-d) (by decide)).1).2.1
  rw [shift, Nat.sub_add_cancel le] at a
  have b := (bounds (outer (decimalOrbit 196 t))).1
  unfold cap state
  omega

/-- Even without a loss, the putative quadratic obstruction is present if
    just the innermost (one-step) projection fails the actual-width test. -/
theorem overlap {t : Nat} (weak : seen t 1 ≤ 10*width (state t)) (r : Nat) (le : r ≤ t) :
    2*total (seen t) r + 5*(r*(r+1)) ≤ 2*total (cap t) r + 30*r := by
  have floorSum : 2*(r*(10*width (state t))) + 5*(r*(r+1)) ≤
      2*total (cap t) r + 30*r := by
    induction r with
    | zero => simp [total]
    | succ r ih =>
      have a := ih (by omega)
      have b := growth_floor t (r+1) le
      rw [total, Nat.succ_mul r (10*width (state t)), Nat.succ_mul r (r.succ+1), Nat.mul_succ r r.succ,
          Nat.succ_eq_add_one r]
      omega
  have h := Nat.le_trans (max_seen t r le) (Nat.mul_le_mul_left r weak)
  omega

def paid (t d : Nat) : Prop := cap t d < seen t d

theorem earlier {t d e : Nat} (p : paid t d) (le : d ≤ t) (lt : e ≤ d) : paid t e := by
  induction d with
  | zero => simpa [show e = 0 by omega] using p
  | succ d ih =>
    by_cases h : e = d+1
    · rwa [h]
    have b := nested t d le
    unfold paid at *
    exact ih (by omega) (by omega) (by omega)

theorem offsets (j h : Nat) :
    Probe.pass h (front j) (width (state j)) = true ↔
      ∀ d, 0 < d → d ≤ h → paid (j+d) d := by
  have general (i k : Nat) :
      Probe.pass k (ray j i) (width (state j)+i) = true ↔
        ∀ d, i < d → d ≤ i+k → paid (j+d) d := by
    induction k generalizing i with
    | zero => simp [Probe.pass]; intros; omega
    | succ k ih =>
      rw [Probe.pass, Bool.and_eq_true, decide_eq_true_eq, Nat.add_assoc, ← ray, ih]
      have atOne : paid (j+(i+1)) (i+1) ↔
          10*(width (state j)+(i+1)) < credit (ray j (i+1)) := by
        unfold paid seen cap
        rw [Nat.add_sub_cancel]
      constructor
      · rintro ⟨⟨_,yes⟩,hs⟩ d hd he
        by_cases h : d = i+1
        · subst d; exact atOne.mpr yes
        exact hs d (by omega) (by omega)
      · intro all
        have a := atOne.mp (all (i+1) (by omega) (by omega))
        refine ⟨⟨?_,a⟩,fun d hd he => all d (by omega) (by omega)⟩
        apply Classical.byContradiction; intro h
        have e := List.eq_nil_of_length_eq_zero (show (ray j i).length = 0 by omega)
        rw [ray,e] at a
        have z : credit (Probe.next []) = 0 := rfl
        rw [z] at a
        omega
  simpa [ray] using general 0 h

theorem failed {j : Nat} (start : 260 ≤ j) :
    Probe.test j = false ↔
      ∃ t, j < t ∧ t-j ≤ needed t ∧ ¬paid t (t-j) := by
  have h : Probe.test j = true ↔ ∀ d, 0 < d → d ≤ horizon j → paid (j+d) d :=
    offsets j (horizon j)
  rw [← Bool.not_eq_true, h]
  constructor
  · intro bad
    apply Classical.byContradiction; intro no
    apply bad
    intro d hd le
    apply Classical.byContradiction; intro x
    apply no
    refine ⟨j+d,by omega,?_,by rwa [Nat.add_sub_cancel_left]⟩
    unfold horizon at le
    unfold needed
    omega
  · rintro ⟨t,lt,near,miss⟩ ok
    apply miss
    have a := ok (t-j) (by omega) (by unfold horizon; unfold needed at near; omega)
    rwa [show j+(t-j)=t by omega] at a

end Endpoint
open Endpoint

/-- This particular summed bound cannot rescue a failed actual-width
    one-step test, regardless of the number of lags combined. -/
theorem decimal_overlap_limit (t r : Nat) (le : r ≤ t)
    (gain : 2*total (cap t) r + 30*r < 2*total (seen t) r + 5*(r*(r+1))) :
    10*width (state t) < seen t 1 ∧
    9*mirrorMass (state t) < mirrorEnergy (state t) := by
  have pos : 10*width (state t) < seen t 1 := by
    apply Classical.byContradiction; intro no
    have h := overlap (Nat.le_of_not_gt no) r le
    omega
  have one : 1 ≤ t := by
    apply Classical.byContradiction; intro no
    have : r = 0 := by omega
    subst r
    simp [total] at gain
  obtain ⟨p,h⟩ := fits t 1 one
  obtain ⟨_,_,sym,_⟩ := real_run (state t) (span 196 t (by decide)).1
  have out := outside _ ((symmetric_iff _).mpr sym) (ray (t-1) 1).length (by simpa [width] using h)
  have eq := List.prefix_iff_eq_take.mp p
  unfold FoldInverse.row at eq
  rw [← eq] at out
  have e := identity (pairs (digits 10 (state t)))
  rw [pairs_length] at e
  unfold width seen at pos
  unfold mirrorMass mirrorEnergy
  exact ⟨pos,by omega⟩

end Continuum
