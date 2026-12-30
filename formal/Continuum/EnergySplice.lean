import Continuum.Energy

namespace Continuum
open RA
namespace Splice

def original : Nat := 1012162441407446053213140909072930257677066285672601360834538053216166592570676862028280909141302351644694244161219
def alternative : Nat := 1012162441407446053213140909072930257677068662276105360834538056236169215570676862028280909141302351644694244161219

private def walk : Nat → List Nat → List Nat
  | 0, l => l
  | t+1, l => addCols (pairs (walk t l)) 0

private theorem walk_eq (n t : Nat) (hn : 0 < n) :
    walk t (digits 10 n) = digits 10 (decimalOrbit n t) ∧ 0 < decimalOrbit n t := by
  induction t with
  | zero => exact ⟨rfl,hn⟩
  | succ t ih =>
    obtain ⟨_,good,_⟩ := real_run _ ih.2
    let r := run _ 0 good (by omega)
    have hp : 0 < reverseAdd (decimalOrbit n t) := by
      have := ih.2
      unfold reverseAdd
      omega
    have hc := canonical _ r.valid (reverseAdd (decimalOrbit n t) + 1)
      (by rw [decimal_mirror_add_correct]; omega)
    rw [decimal_mirror_add_correct] at hc
    rw [walk, ih.1, decimalOrbit]
    exact ⟨by simpa [digits, Nat.ne_of_gt hp] using hc.symm, hp⟩

set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

theorem actual : decimalOrbit 196 260 = original := by
  have h : val (walk 260 (digits 10 196)) = original := by decide +kernel
  obtain ⟨eq,pos⟩ := walk_eq 196 260 (by decide)
  rw [eq] at h
  have hv := (extract (decimalOrbit 196 260) (decimalOrbit 196 260 + 1) (by omega)).1
  exact (show val (digits 10 (decimalOrbit 196 260)) = decimalOrbit 196 260 by
    simpa [digits, Nat.ne_of_gt pos] using hv).symm.trans h

def summary (n : Nat) :=
  let d := digits 10 n
  (d.length, n % 99, d.take 42, d.reverse.take 42, mirrorMass n, mirrorEnergy n)

theorem agree :
    summary alternative = summary original ∧
    summary (reverseAdd alternative) = summary (reverseAdd original) := by
  simp only [summary, Prod.mk.injEq]
  repeat' apply And.intro
  all_goals decide +kernel

theorem fails :
    mirrorEnergy (decimalOrbit alternative 188) + 22 =
      9 * mirrorMass (decimalOrbit alternative 188) := by
  unfold mirrorEnergy mirrorMass
  rw [← (walk_eq alternative 188 (by decide)).1]
  decide +kernel

end Splice
open Splice

/-- Two genuine, consecutive summaries of the 196 orbit cannot establish
    persistence for every positive input with those same summaries. -/
theorem decimal_splice_obstruction :
    ∃ n : Nat, 0 < n ∧ summary n = summary (decimalOrbit 196 260) ∧
      summary (reverseAdd n) = summary (decimalOrbit 196 261) ∧
      mirrorEnergy (decimalOrbit n 188) + 22 = 9 * mirrorMass (decimalOrbit n 188) := by
  have h : decimalOrbit 196 261 = reverseAdd original := congrArg reverseAdd actual
  rw [h, actual]
  exact ⟨alternative, by decide, agree.1, agree.2, fails⟩

end Continuum
