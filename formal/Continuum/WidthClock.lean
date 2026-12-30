import Continuum.WidthReturn

namespace Continuum
open RA EnergySearch FoldInverse WidthReturn
namespace WidthClock

def candidates (x z : Nat) :=
  (List.range 5).filter fun k => z%9 == (x%9 * 2^(1+k))%9

theorem phases (t : Nat) :
    (decimalOrbit 196 t)%9 ∈ [1,2,4,5,7,8] := by
  rw [(decimal_orbit_residues t).1]
  induction t with
  | zero => decide
  | succ t ih =>
    rw [Nat.pow_succ,← Nat.mul_assoc]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ih ⊢
    omega

theorem identify (t k z : Nat) (h : Block (decimalOrbit 196 t) k z) :
    candidates (decimalOrbit 196 t) z = [k] := by
  have hk := (block_size _ _ _ (span 196 t (by decide)).1 h).2.2
  have hz : z = decimalOrbit 196 (t+(1+k)) := by
    rw [h.2.2.1,← shift]
    exact join (decimalOrbit 196 t) 1 k
  have res : z%9 = ((decimalOrbit 196 t)%9 * 2^(1+k))%9 := by
    rw [hz,(decimal_orbit_residues _).1,(decimal_orbit_residues t).1,
      Nat.pow_add,← Nat.mul_assoc,Nat.mod_mul_mod]
  have table : ∀ x : Fin 9, ∀ j : Fin 5, x.val ∈ [1,2,4,5,7,8] →
      ((List.range 5).filter fun i => (x.val*2^(1+j.val))%9 == (x.val*2^(1+i))%9) = [j.val] :=
    by decide +kernel
  unfold candidates
  simp only [res]
  exact table ⟨_,Nat.mod_lt _ (by decide)⟩ ⟨k,by omega⟩ (phases t)

def Clear (x z : Nat) := ∀ k ∈ candidates x z, Test (reverseAdd x) k z

end WidthClock
open WidthClock

/-- On 196, the adjacent checkpoints alone determine the length and
    exact carry coverage of the entire intervening width. -/
theorem decimal_width_clock (t k z : Nat) (h : Block (decimalOrbit 196 t) k z) :
    candidates (decimalOrbit 196 t) z = [k] ∧
    (Clear (decimalOrbit 196 t) z ↔ Safe (reverseAdd (decimalOrbit 196 t)) k) := by
  have clock := identify t k z h
  refine ⟨clock,?_⟩
  have pos := (span 196 t (by decide)).1
  have le := (block_size _ _ _ pos h).2.2
  simp only [Clear,clock,List.mem_singleton,forall_eq]
  rw [h.2.2.1]
  exact decimal_endpoint_test _ k (by unfold reverseAdd; omega) h.2.1 le

end Continuum

#print axioms Continuum.decimal_width_clock
