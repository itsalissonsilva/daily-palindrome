import Continuum.WindowCheck
import Continuum.EnergyBase

namespace Continuum
open EnergySearch RA Rooted Bands InsideCredit FoldInverse BaseProof
namespace WindowCheck

theorem succOrbit (n k : Nat) :
    decimalOrbit (reverseAdd n) k = decimalOrbit n (k+1) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg reverseAdd ih

theorem sound (cs : List (Nat × Nat)) (n m a b : Nat) (pn : 0 < n) (pm : 0 < m)
    (h : Agree (row n) (row m) a b) (ok : check cs (row n) a b = true)
    (k : Nat) (le : k ≤ cs.length) :
    9*mirrorMass (decimalOrbit m k) < mirrorEnergy (decimalOrbit m k) := by
  induction cs generalizing n m a b k with
  | nil =>
    rw [check,funded,decide_eq_true_eq] at ok
    rw [show k = 0 by simpa using le]
    exact decimal_inner_payment pm h ok.1 ok.2.1 ok.2.2
  | cons ij cs ih =>
    obtain ⟨i,j⟩ := ij
    rw [check,Bool.and_eq_true,Bool.and_eq_true,funded,decide_eq_true_eq,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨ord,room,pay⟩,li,rj,fit,left,right⟩,tail⟩ := ok
    cases k with
    | zero => exact decimal_inner_payment pm h ord room pay
    | succ k =>
      have path : Track n a b 1 (i+(width (reverseAdd n)-width n)) (j+1) :=
        Track.more (Track.zero n a b) ord li rj fit left right
      have eq (x : Nat) : (row x).length = width x := pairs_length _
      rw [advance_real n pn,eq,eq] at tail
      rw [← succOrbit]
      exact ih (reverseAdd n) (reverseAdd m) _ _ (by unfold reverseAdd; omega) (by unfold reverseAdd; omega)
        (decimal_shared_bands pn pm h path) tail k (by simpa using le)

theorem final_row {j d : Nat} {p : List Nat} (h : Block (replay j) d p) :
    p = replay (j+d) := by
  obtain ⟨ok⟩ := h
  induction d generalizing j with
  | zero =>
    rw [verify,beq_iff_eq] at ok
    exact ok.symm
  | succ d ih =>
    rw [verify,Bool.and_eq_true] at ok
    rw [show j+d.succ = j+1+d by omega]
    exact ih (j := j+1) ok.2

set_option maxRecDepth 16384 in
theorem connected : row refSeed = row (decimalOrbit 196 2000) := by
  have h : Block (replay 0) 1739 (row refSeed) :=
    join (join (join (join (join (join (join band0 band1) band2) band3) band4) band5) band6) band7
  exact (final_row h).trans (replay_eq _)

end WindowCheck
open WindowCheck

/-- The 84 discarded digit slots may take arbitrary values. Only the
    retained mirror sums of the step-2000 word are required. -/
theorem decimal_2000_window (m : Nat) (pm : 0 < m)
    (h : Agree (row (decimalOrbit 196 2000)) (row m) 208 250) :
    (∀ k ≤ 24, 9*mirrorMass (decimalOrbit m k) < mirrorEnergy (decimalOrbit m k)) ∧
    (∀ k, 0 < k → k ≤ 24 → ¬ IsPalindrome 10 (decimalOrbit m k)) := by
  rw [← connected] at h
  have safe (k : Nat) (le : k ≤ 24) :=
    WindowCheck.sound cuts refSeed m _ _ (by unfold refSeed; decide) pm h checked k le
  refine ⟨safe,?_⟩
  rintro (_|k) pos le hit
  · omega
  have a := safe k (by omega)
  have b := safe (k+1) le
  rw [decimalOrbit] at hit b
  rcases decimal_energy_dichotomy _ (span m k pm).1 hit with u|u <;> omega

end Continuum
