import Continuum.Trail

namespace Continuum
open RA Inherit EnergySearch EnergyBarrier SplitBound Rooted
namespace Residual

/-- Excess above nine plus the residue classes 0, 1, -1 modulo nine. -/
def weight (q : Nat) : Nat :=
  18*(q-9) + (if q%9 = 0 then 18 else 0) +
    (if q%9 = 1 ∨ q%9 = 8 then 12 else 0)

def score (p : List Nat) := (p.map weight).sum
def excess (p : List Nat) := (p.map (fun q => q-9)).sum

theorem single (q : Nat) (h : q ≤ 18) :
    q*q+20-9*q = 18*(q-9) + ((q%9)*(q%9)+20-9*(q%9)) ∧
    weight q ≤ q*q+20-9*q := by
  have tab : (List.range 19).all (fun u => decide
      (u*u+20-9*u = 18*(u-9) + ((u%9)*(u%9)+20-9*(u%9)) ∧
       weight u ≤ u*u+20-9*u)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp tab q (List.mem_range.mpr (by omega)))

theorem decompose (p : List Nat) (b : bounded p) :
    credit p = 18*excess p + credit (p.map (·%9)) ∧ score p ≤ credit p := by
  induction p with
  | nil => simp [credit,excess,score]
  | cons q p ih =>
    have a := single q (b 0 (by simp))
    have c : bounded p := by
      intro i hi
      exact b (i+1) (by simpa)
    have s := ih c
    unfold excess score at s ⊢
    simp only [credit,List.map_cons,List.sum_cons,Nat.mul_add]
    omega

def portion (p : List Nat) := p.take (38*p.length/100)

theorem root_bound (i : Nat) : bounded (portion (replay i)) := by
  rw [replay_eq]
  let t := 261+i
  have pr : portion (replay i) <+: replay i := List.take_prefix _ _
  rw [replay_eq] at pr
  intro j hj
  have lt := Nat.lt_of_lt_of_le hj pr.length_le
  rw [get _ _ hj, pr.getElem hj, ← get _ _ lt]
  exact ((real_run _ (span 196 t (by decide)).1).2.1 j lt).1

theorem enough (i : Nat)
    (h : 52*(replay i).length < 5*score (portion (replay i))) :
    rich (replay i) := by
  have e := (decompose _ (root_bound i)).2
  unfold rich
  unfold portion at e h
  omega

theorem margin (t : Nat) (ht : 261 ≤ t) (h : rich (replay (t-261))) :
    45*mirrorMass (state t) + 4*width (state t) < 5*mirrorEnergy (state t) := by
  rw [replay_eq,show 261+(t-261) = t by omega] at h
  let p := pairs (digits 10 (state t))
  change rich p at h
  have sy := (real_run _ (span 196 t (by decide)).1).2.2.1
  have o := outside p ((symmetric_iff p).mpr sy) (38*p.length/100) (by omega)
  have e := identity p
  have len : p.length = width (state t) := pairs_length _
  change 45*p.sum + 4*width (state t) < 5*(p.map fun a => a*a).sum
  unfold rich at h
  omega

end Residual
open Residual

/-- No retention hypothesis is needed to convert exterior credit to energy. -/
theorem decimal_exterior_margin (t : Nat) (ht : 261 ≤ t)
    (h : 52*(replay (t-261)).length < 5*score (portion (replay (t-261)))) :
    rich (replay (t-261)) ∧
    45*mirrorMass (state t) + 4*width (state t) < 5*mirrorEnergy (state t) :=
  ⟨enough _ h, margin t ht (enough _ h)⟩

end Continuum
