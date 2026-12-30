import Continuum.Inheritance

namespace Continuum
open RA EnergySearch EnergyBarrier Inherit Renewal
namespace Deficit

/-- Continue through an unpaid offset to measure the same terminal time. -/
def ray (j : Nat) : Nat → List Nat
  | 0 => front j
  | d+1 => Probe.next (ray j d)

theorem bound (j d : Nat) : bounded (ray j d) := by
  cases d with
  | zero => exact front_bound j
  | succ d => exact bound_next _

theorem slide (j d : Nat) : ray j (d+1) <+: ray (j+1) d := by
  induction d with
  | zero => exact front_step j
  | succ d ih => exact monotone ih (bound _ _)

theorem terminal (j d : Nat) : ray j d <+: front (j+d) := by
  induction d generalizing j with
  | zero => exact List.prefix_rfl
  | succ d ih =>
    rw [show j+d.succ = j+1+d by omega]
    exact (slide j d).trans (ih (j+1))

def seen (t d : Nat) := credit (ray (t-d) d)
def cap (t d : Nat) := 10*(width (state (t-d))+d)

theorem nested (t d : Nat) (le : d < t) :
    seen t (d+1) ≤ seen t d ∧ cap t d ≤ cap t (d+1) := by
  have a := credit_le (slide (t-(d+1)) d)
  have b := widths (t-(d+1))
  rw [show t-(d+1)+1 = t-d by omega] at a b
  exact ⟨a,by unfold cap; omega⟩

theorem fits (t d : Nat) (le : d ≤ t) :
    ray (t-d) d <+: FoldInverse.row (state t) ∧
    (ray (t-d) d).length + (ray (t-d) d).length ≤ width (state t) := by
  have q := terminal (t-d) d
  rw [Nat.sub_add_cancel le] at q
  refine ⟨q.trans (List.take_prefix _ _), ?_⟩
  have sz := q.length_le
  rw [front,List.length_take,rad] at sz
  omega

theorem charge {t : Nat} (loss : EnergyLoss t) (d : Nat) (le : d ≤ t) :
    seen t d + 5*d ≤ cap t d + 15 := by
  obtain ⟨p,k⟩ := fits t d le
  have h := forced_shortfall loss (t-d) d _ (Nat.sub_add_cancel le) k
  dsimp only at h
  unfold seen cap state
  have e := List.prefix_iff_eq_take.mp p
  unfold state at e
  rw [← e] at h
  omega

/-- The signed sum is total cap minus total seen, without Nat truncation. -/
def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | r+1 => total f r + f (r+1)

theorem max_seen (t r : Nat) (le : r ≤ t) :
    total (seen t) r ≤ r * seen t 1 := by
  have one (d : Nat) (hd : d+1 ≤ t) : seen t (d+1) ≤ seen t 1 := by
    induction d with
    | zero => exact Nat.le_refl _
    | succ d ih => exact Nat.le_trans (nested t (d+1) (by omega)).1 (ih (by omega))
  induction r with
  | zero => simp [total]
  | succ r ih =>
    rw [total, Nat.succ_mul]
    exact Nat.add_le_add (ih (by omega)) (one r le)

end Deficit
open Deficit

/-- All offsets refer to a single endpoint. A signed shortfall of
    at least 5r(r+1)/2 - 15r is mandatory at a first loss. -/
theorem decimal_quadratic_deficit {t : Nat} (loss : EnergyLoss t) (r : Nat) (le : r ≤ t) :
    2*total (seen t) r + 5*(r*(r+1)) ≤ 2*total (cap t) r + 30*r := by
  induction r with
  | zero => simp [total]
  | succ r ih =>
    have a := ih (by omega)
    have b := Deficit.charge loss (r+1) le
    rw [total, total, Nat.succ_mul r (r.succ+1), Nat.mul_succ r r.succ, Nat.succ_eq_add_one r]
    omega

end Continuum
