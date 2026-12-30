import Continuum.BoxWindow

namespace Continuum
open RA Rooted EnergySearch FoldInverse BoxRules
namespace BoxRenewal

def after : Nat → List Box → List Box
  | 0, x => x
  | k+1, x => after k (BoxRules.next x)

theorem reach {m : Nat} (pos : 0 < m) {x : List Box} (h : Bound x (row m))
    {d : Nat} (v : pass d x = true) {k : Nat} (le : k ≤ d) :
    Bound (after k x) (row (decimalOrbit m k)) := by
  induction d generalizing m k x with
  | zero =>
    rw [show k = 0 by omega]
    exact h
  | succ d ih =>
    rw [pass,Bool.and_eq_true,Bool.and_eq_true] at v
    cases k with
    | zero => exact h
    | succ k =>
      rw [after,← WindowCheck.succOrbit]
      exact ih (by unfold reverseAdd; omega) (next_real pos h v.1.2) v.2 (by omega)

def admits (C : List Box → Prop) (n : Nat) :=
  ∃ x, C x ∧ Bound x (row n)

/-- Check through offset d. At checkpoint d+1 replay the final r+1
    additions exactly from every completion of the earlier hull.
    The successor may depend on the realized word. -/
def closed (C : List Box → Prop) : Prop :=
  ∀ x, C x → ∃ k r, pass (k+r) x = true ∧
    ∀ m, 0 < m → Bound (after k x) (row m) →
      admits C (decimalOrbit m (r+1))

theorem safe_forever {C : List Box → Prop} (inv : closed C) (t m : Nat)
    (pos : 0 < m) (entry : admits C m) :
    9*mirrorMass (decimalOrbit m t) < mirrorEnergy (decimalOrbit m t) := by
  induction t using Nat.strongRecOn generalizing m with
  | ind t ih =>
    obtain ⟨x,c,h⟩ := entry
    obtain ⟨k,r,pay,renew⟩ := inv x c
    by_cases done : t ≤ k+r
    · exact decimal_box_pass pos h pay t done
    have join (n i j : Nat) : decimalOrbit (decimalOrbit n i) j = decimalOrbit n (i+j) := by
      induction j with
      | zero => rfl
      | succ j hj => exact congrArg reverseAdd hj
    have again := renew _ (span m k pos).1 (reach pos h pay (Nat.le_add_right _ _))
    rw [join] at again
    have g := ih (t-(k+(r+1))) (by omega) _ (span m _ pos).1 again
    rwa [join,show k+(r+1)+(t-(k+(r+1))) = t by omega] at g

end BoxRenewal
open BoxRenewal

theorem decimal_renewal_cover (C : List Box → Prop)
    (initial : BoxRenewal.admits C (decimalOrbit 196 2000))
    (preserved : closed C) :
    (∀ t, 261 ≤ t → 9*mirrorMass (decimalOrbit 196 t) < mirrorEnergy (decimalOrbit 196 t)) ∧
    (∀ t, 0 < t → ¬IsPalindrome 10 (decimalOrbit 196 t)) := by
  have good (t : Nat) (ht : 261 ≤ t) :
      9*mirrorMass (decimalOrbit 196 t) < mirrorEnergy (decimalOrbit 196 t) := by
    by_cases e : t ≤ 2115
    · exact decimal_box_base.1 t ht e
    have h := safe_forever preserved (t-2000) _ (span 196 2000 (by decide)).1 initial
    rwa [shift,show 2000+(t-2000) = t by omega] at h
  exact ⟨good,decimal_energy_reduction good⟩

end Continuum
