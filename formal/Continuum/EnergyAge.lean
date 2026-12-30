import Continuum.EnergyBarrier

namespace Continuum
open RA
namespace EnergySearch

def width (n : Nat) := (digits 10 n).length
def outer (n : Nat) := digit (pairs (digits 10 n)) 0

/-- Potentials for fastest and slowest possible growth. -/
def fast (s : Nat) :=
  if s ≤ 1 then 3 else if s ≤ 3 then 2 else if s ≤ 9 then 1 else if s = 10 then 2 else 0

def slow (s : Nat) :=
  if s ≤ 1 then 0 else if s ≤ 3 then 1 else if s ≤ 7 then 2 else if s ≤ 15 then 3 else 4

theorem bounds (s : Nat) : fast s ≤ 3 ∧ slow s ≤ 4 := by
  constructor
  · unfold fast; repeat' first | split | omega
  · unfold slow; repeat' first | split | omega

private theorem transition (s u g : Nat) (hs : 0 < s) (hb : s ≤ 18)
    (hu : u ≤ 1) (hg : g = (s+u)/10) :
    let t := s%10 + (if g = 0 then (s+u)%10 else 1)
    2*g + fast s ≤ 1 + fast t ∧ 1 + slow s ≤ 4*g + slow t := by
  subst g
  have check : (List.range 18).all (fun i => [0,1].all fun b =>
    let a := i+1
    let c := (a+b)/10
    let v := a%10 + (if c = 0 then (a+b)%10 else 1)
    decide (2*c + fast a ≤ 1 + fast v ∧ 1 + slow a ≤ 4*c + slow v)) = true := by
    decide +kernel
  have h := List.all_eq_true.mp check (s-1) (List.mem_range.mpr (by omega))
  have hu' : u ∈ ([0,1] : List Nat) := by simp; omega
  have e := List.all_eq_true.mp h u hu'
  rw [show s-1+1 = s by omega] at e
  exact of_decide_eq_true e

theorem step_age (n : Nat) (hn : 0 < n) :
    2 * width (reverseAdd n) + fast (outer n) ≤ 2 * width n + 1 + fast (outer (reverseAdd n)) ∧
    4 * width n + 1 + slow (outer n) ≤ 4 * width (reverseAdd n) + slow (outer (reverseAdd n)) := by
  obtain ⟨⟨r⟩, good, sym, pos⟩ := real_run n hn
  unfold width outer
  rw [← pairs_length (digits 10 n)]
  generalize hp : pairs (digits 10 n) = p at *
  generalize hy : digits 10 (reverseAdd n) = y at *
  have size := r.size
  have bit := r.bit p.length
  have lo := r.col 0 pos
  rw [r.init] at lo
  have bot := r.bound 0 pos
  have hi := r.col (p.length-1) (by omega)
  have top := r.bound (p.length-1) (by omega)
  have sy := sym 0 pos
  rw [Nat.sub_zero] at sy
  rw [← sy, show p.length-1+1 = p.length by omega] at hi
  have sp := (good (p.length-1) (by omega)).2 (by omega)
  rw [← sy] at sp
  have h := transition (digit p 0) (r.c (p.length-1)) (r.c p.length) sp
    (good 0 pos).1 (r.bit _) (by omega)
  have out : digit (pairs y) 0 = digit p 0 % 10 +
      (if r.c p.length = 0 then (digit p 0 + r.c (p.length-1))%10 else 1) := by
    rw [pair_at _ _ (by omega), Nat.sub_zero]
    split
    · rw [show y.length = p.length by omega]; omega
    · rw [show y.length-1 = p.length by omega, r.last]; omega
  rw [out]
  dsimp only at h
  omega

theorem span (n d : Nat) (hn : 0 < n) :
    let z := decimalOrbit n d
    0 < z ∧ 2 * width z + fast (outer n) ≤ 2 * width n + d + fast (outer z) ∧
    4 * width n + d + slow (outer n) ≤ 4 * width z + slow (outer z) := by
  induction d with
  | zero => simp [decimalOrbit, hn]
  | succ d ih =>
    dsimp only at ih ⊢
    rw [decimalOrbit]
    have h := step_age _ ih.1
    have hp : 0 < reverseAdd (decimalOrbit n d) := by unfold reverseAdd; omega
    omega

private def go : Nat → List Nat → List Nat
  | 0, d => d
  | t+1, d => addCols (pairs (go t d)) 0

private theorem go_eq (t : Nat) :
    go t (digits 10 196) = digits 10 (decimalOrbit 196 t) ∧ 0 < decimalOrbit 196 t := by
  induction t with
  | zero => exact ⟨rfl, by decide⟩
  | succ t ih =>
    obtain ⟨_,good,_⟩ := real_run _ ih.2
    let r := run _ 0 good (by omega)
    have hp : 0 < reverseAdd (decimalOrbit 196 t) := by
      have := ih.2
      unfold reverseAdd
      omega
    have hc := canonical _ r.valid (reverseAdd (decimalOrbit 196 t) + 1)
      (by rw [decimal_mirror_add_correct]; omega)
    rw [decimal_mirror_add_correct] at hc
    rw [go, ih.1, decimalOrbit]
    exact ⟨by simpa [digits, Nat.ne_of_gt hp] using hc.symm, hp⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem anchor :
    width (decimalOrbit 196 261) = 116 ∧ outer (decimalOrbit 196 261) = 1 ∧
    0 < decimalOrbit 196 261 := by
  obtain ⟨e, pos⟩ := go_eq 261
  refine ⟨?_, ?_, pos⟩
  · unfold width; rw [← e]; decide +kernel
  · unfold outer; rw [← e]; decide +kernel

theorem shift (t d : Nat) :
    decimalOrbit (decimalOrbit 196 t) d = decimalOrbit 196 (t+d) := by
  induction d with
  | zero => rfl
  | succ d ih => exact congrArg reverseAdd ih

end EnergySearch
open EnergySearch

/-- A width-W row of this tail needs at least 2W-232 additions after the anchor. -/
theorem decimal_energy_age (t : Nat) (ht : 261 ≤ t) :
    let n := decimalOrbit 196 t
    2 * width n + 29 ≤ t ∧ t + 199 ≤ 4 * width n := by
  obtain ⟨w,o,pos⟩ := anchor
  have h := span _ (t-261) pos
  dsimp only at h ⊢
  rw [shift, show 261+(t-261) = t by omega, w, o] at h
  have f : fast 1 = 3 := rfl
  have s : slow 1 = 0 := rfl
  have b := bounds (outer (decimalOrbit 196 t))
  omega

end Continuum
