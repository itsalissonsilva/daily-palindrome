import Continuum.SwitchCredit

namespace Continuum
open RA EnergyBarrier Inherit Residual Rooted
namespace Compensation

def omitted (q : Nat) :=
  let r := q%9
  if r = 0 then 2 else if r = 2 ∨ r = 7 then 6 else if r = 3 ∨ r = 6 then 2 else 0

def missing (p : List Nat) := (p.map omitted).sum

theorem exact_score (p : List Nat) (b : bounded p) :
    credit p = score p + missing p := by
  induction p with
  | nil => simp [credit,score,missing]
  | cons q p ih =>
    have tab : (List.range 19).all (fun u => decide
        (u*u+20-9*u = weight u + omitted u)) = true := by decide +kernel
    have h := of_decide_eq_true (List.all_eq_true.mp tab q
      (List.mem_range.mpr (Nat.lt_succ_of_le (b 0 (by simp)))))
    have bp : bounded p := fun i hi => b (i+1) (by simpa)
    have e := ih bp
    unfold score missing at e ⊢
    simp only [credit,List.map_cons,List.sum_cons]
    omega

end Compensation
open Compensation

theorem decimal_residue_rescue (i limit : Nat) :
    let p := portion (replay i)
    limit < credit p ↔ limit < score p ∨ limit - score p < missing p := by
  dsimp only
  rw [exact_score _ (root_bound _)]
  omega

end Continuum
