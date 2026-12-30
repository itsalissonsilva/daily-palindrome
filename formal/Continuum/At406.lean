import Continuum.Endpoint

namespace Continuum
open RA EnergySearch EnergyBarrier Inherit Deficit Rooted

namespace At406

def iterate (w : List Nat) : Nat → List Nat
  | 0 => w
  | d+1 => Probe.next (iterate w d)

def start (p : List Nat) := p.take (9*p.length/20)

theorem part (i d : Nat) (h : 261+i+d = 406) :
    seen 406 d = credit (iterate (start (replay i)) d) ∧
    cap 406 d = 10*((replay i).length+d) := by
  have e : (replay i).length = width (state (261+i)) := by
    rw [replay_eq, FoldInverse.row,pairs_length]; rfl
  have f : start (replay i) = front (261+i) := by
    rw [start,e,replay_eq]; rfl
  have g (j : Nat) : ray (261+i) j = iterate (start (replay i)) j := by
    induction j with
    | zero => exact f.symm
    | succ j ih => rw [ray, iterate, ih]
  rw [seen,cap,show 406-d = 261+i by omega,g,e]
  exact ⟨rfl,rfl⟩

set_option maxHeartbeats 36000000
set_option maxRecDepth 32768

theorem lag1 : seen 406 1 = 1924 ∧ cap 406 1 = 1810 := by
  have e := part 144 1 (by decide)
  rw [e.1,e.2]
  decide +kernel

theorem lag2 : seen 406 2 = 1852 ∧ cap 406 2 = 1810 := by
  have e := part 143 2 (by decide)
  rw [e.1,e.2]
  decide +kernel

theorem lag3 : seen 406 3 = 1852 ∧ cap 406 3 = 1810 := by
  have e := part 142 3 (by decide)
  rw [e.1,e.2]
  decide +kernel

theorem lag4 : seen 406 4 = 1822 ∧ cap 406 4 = 1820 := by
  have e := part 141 4 (by decide)
  rw [e.1,e.2]
  decide +kernel

theorem lag5 : seen 406 5 = 1716 ∧ cap 406 5 = 1830 := by
  have e := part 140 5 (by decide)
  rw [e.1,e.2]
  decide +kernel

theorem lag6 : seen 406 6 = 1716 ∧ cap 406 6 = 1830 := by
  have e := part 139 6 (by decide)
  rw [e.1,e.2]
  decide +kernel

theorem totals : total (seen 406) 6 = 10882 ∧ total (cap 406) 6 = 10910 := by
  simp only [total,lag1.1,lag1.2,lag2.1,lag2.2,lag3.1,lag3.2,lag4.1,lag4.2,lag5.1,lag5.2,lag6.1,lag6.2]
  decide

end At406
open At406

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
theorem decimal_quadratic_control :
    Renewal.needed 406 = 6 ∧
    2*total (seen 406) 6 + 5*(6*7) ≤ 2*total (cap 406) 6 + 30*6 ∧
    10*width (state 406)*6 < total (seen 406) 6 := by
  have w : width (state 406) = 181 := by
    have e : (replay 145).length = width (state 406) := by
      rw [replay_eq, FoldInverse.row, pairs_length]; rfl
    rw [← e]
    decide +kernel
  rw [totals.1,totals.2,w]
  decide

end Continuum
