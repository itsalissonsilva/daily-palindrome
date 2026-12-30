import Continuum.Rooted

namespace Continuum
open EnergyBarrier Rooted FoldInverse
namespace BaseProof

/-- Check positive credit for k successive rows and bind the next row.
    Adjacent certificates are joined by the complete folded row. -/
def verify (last : List Nat) : Nat → List Nat → Bool
  | 0, p => p == last
  | k+1, p => decide (20*p.length < credit p) && verify last k (advance p)

structure Block (p : List Nat) (k : Nat) (q : List Nat) : Prop where
  ok : verify q k p = true

theorem join {p q r : List Nat} {a b : Nat}
    (u : Block p a q) (v : Block q b r) : Block p (a+b) r := by
  obtain ⟨h⟩ := u
  constructor
  induction a generalizing p with
  | zero =>
    rw [verify, beq_iff_eq] at h
    rw [h, Nat.zero_add]
    exact v.ok
  | succ a ih =>
    rw [verify, Bool.and_eq_true] at h
    rw [Nat.succ_add, verify, Bool.and_eq_true]
    exact ⟨h.1, ih h.2⟩

theorem sound {q : List Nat} (k j : Nat)
    (h : Block (replay j) k q) (i : Nat) (lt : i < k) :
    20*(replay (j+i)).length < credit (replay (j+i)) := by
  have ok := h.ok
  clear h
  induction k generalizing i j with
  | zero => omega
  | succ k ih =>
    rw [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
    cases i with
    | zero => exact ok.1
    | succ i =>
      rw [show j+i.succ = j+1+i by omega]
      exact ih (j+1) i (by omega) ok.2

theorem from_block {q} (h : Block root 1739 q) (t : Nat) (lo : 261 ≤ t) (hi : t < 2000) :
    9*mirrorMass (decimalOrbit 196 t) < mirrorEnergy (decimalOrbit 196 t) := by
  have e := sound 1739 0 h (t-261) (by omega)
  rw [Nat.zero_add, replay_eq, show 261+(t-261) = t by omega] at e
  have a := identity (FoldInverse.row (decimalOrbit 196 t))
  unfold mirrorMass mirrorEnergy
  unfold FoldInverse.row at a e
  omega

end BaseProof
end Continuum
