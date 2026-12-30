import Continuum.PriorCredit
import Continuum.EnergySplice

namespace Continuum
open RA EnergySearch FoldInverse

namespace Rooted

def image (p : List Nat) := val (addCols p 0)
def advance (p : List Nat) := pairs (addCols p 0)
def root := row (reverseAdd Splice.original)

theorem image_real (n : Nat) : image (row n) = reverseAdd n :=
  decimal_mirror_add_correct n

theorem advance_real (n : Nat) (hn : 0 < n) : advance (row n) = row (reverseAdd n) := by
  obtain ⟨_,good,_⟩ := real_run n hn
  have pos : reverseAdd n ≠ 0 := by unfold reverseAdd; omega
  have hc := canonical _ (run _ 0 good (by omega)).valid (reverseAdd n + 1)
    (by rw [decimal_mirror_add_correct]; omega)
  rw [decimal_mirror_add_correct] at hc
  unfold advance row
  rw [← hc]
  simp [digits,pos]

def phase (t : Nat) (n : Nat) : Prop :=
  n % 9 = 196 * 2^t % 9 ∧ n % 11 = 0

/-- Time is counted from the fixed folded anchor. Each inverse edge
    checks the reconstructed integer, including its phase, and the full row. -/
inductive Path : Nat → List Nat → Prop
  | start : Path 0 root
  | step {i p q} (prev : Path i p) (link : p ∈ parents q)
      (emit : advance p = q) (residue : phase (261+i+1) (image p)) :
      Path (i+1) q

theorem root_real : root = row (decimalOrbit 196 261) := by
  change root = row (reverseAdd (decimalOrbit 196 260))
  rw [Splice.actual]
  rfl

theorem forward (i : Nat) : Path i (row (decimalOrbit 196 (261+i))) := by
  induction i with
  | zero => rw [← root_real]; exact .start
  | succ i ih =>
    have pos := (span 196 (261+i) (by decide)).1
    refine .step ih (parent_real _ pos) (advance_real _ pos) ?_
    rw [image_real]
    have e := decimal_orbit_residues (261+i+1)
    exact ⟨e.1, e.2 (by omega)⟩

theorem unique {i p} (path : Path i p) : p = row (decimalOrbit 196 (261+i)) := by
  induction path with
  | start => exact root_real
  | @step i p q prev link emit residue ih =>
    rw [← emit, ih]
    exact advance_real _ (span 196 _ (by decide)).1

def replay : Nat → List Nat
  | 0 => root
  | i+1 => advance (replay i)

theorem replay_eq (i : Nat) : replay i = row (decimalOrbit 196 (261+i)) := by
  induction i with
  | zero => exact root_real
  | succ i ih =>
    rw [replay, ih]
    exact advance_real _ (span 196 _ (by decide)).1

end Rooted
open Rooted

/-- Exact anchored inverse reachability has a unique endpoint at each depth. -/
theorem decimal_anchor_exact (i : Nat) (p : List Nat) :
    Path i p ↔ p = replay i := by
  rw [replay_eq]
  constructor
  · exact unique
  · rintro rfl
    exact forward i

end Continuum
