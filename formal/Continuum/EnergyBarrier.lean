import Continuum.EnergyTransfer
import Continuum.EnergyInverse
import Continuum.Residues
import Continuum.Projection

namespace Continuum
open RA LocalEnergy EnergyInverse
namespace EnergyBarrier

def strong (n : Nat) : Prop :=
  9 * mirrorMass n < mirrorEnergy n ∧
  0 < score (pairs (digits 10 n)) (digits 10 n).length ∧
  0 < score (pairs (digits 10 n)) ((digits 10 n).length + 1)

private def test (n : Nat) : Bool :=
  decide (9 * mirrorMass n < mirrorEnergy n) &&
  decide (0 < score (pairs (digits 10 n)) (digits 10 n).length) &&
  decide (0 < score (pairs (digits 10 n)) ((digits 10 n).length + 1))

theorem test_sound {n : Nat} (h : test n = true) : strong n := by
  simpa [test, strong, and_assoc] using h

def checkRow (j : Nat) : Bool :=
  let n := decimalOrbit 139997 j
  test n && decide (n % 99 = (11 * 2^j) % 99) &&
    (digits 10 n != (digits 10 n).reverse)

theorem row (j : Nat) (h : j < 7) :
    strong (decimalOrbit 139997 j) ∧
    decimalOrbit 139997 j % 99 = (11 * 2^j) % 99 ∧
    ¬ IsPalindrome 10 (decimalOrbit 139997 j) := by
  have all : (List.range 7).all checkRow = true := by decide +kernel
  have ok := List.all_eq_true.mp all j (List.mem_range.mpr h)
  simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at ok
  exact ⟨test_sound ok.1.1, ok.1.2, ok.2⟩

end EnergyBarrier
open EnergyBarrier

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem decimal_energy_guard_loss :
    (∀ j < 7, strong (decimalOrbit 139997 j) ∧
      decimalOrbit 139997 j % 99 = (11 * 2^j) % 99 ∧
      ¬ IsPalindrome 10 (decimalOrbit 139997 j)) ∧
    (let u := decimalOrbit 139997 7
     let v := reverseAdd u
     u % 99 = 22 ∧ v % 99 = 44 ∧
     mirrorEnergy u = 9 * mirrorMass u + 222 ∧
     score (pairs (digits 10 u)) ((digits 10 u).length + 1) = -80 ∧
     mirrorEnergy v + 56 = 9 * mirrorMass v ∧
     ¬ IsPalindrome 10 u ∧ ¬ IsPalindrome 10 v) := by
  refine ⟨row, ?_⟩
  simp only [IsPalindrome]
  decide +kernel

namespace EnergyBarrier

/-- Each column has at most 20 units of energy deficit. -/
def credit : List Nat → Nat
  | [] => 0
  | a :: l => (a*a + 20 - 9*a) + credit l

theorem identity (l : List Nat) :
    credit l + 9*l.sum = (l.map fun a => a*a).sum + 20*l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have h : 9*a ≤ a*a + 20 := by
      by_cases h : 9 ≤ a
      · have := Nat.mul_le_mul_right a h
        omega
      have e : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 := by omega
      rcases e with h|h|h|h|h|h|h|h|h <;> subst a <;> decide
    simp only [credit, List.sum_cons, List.map_cons, List.length_cons, Nat.mul_add]
    omega

private theorem cat (l r : List Nat) : credit (l ++ r) = credit l + credit r := by
  induction l with
  | nil => simp [credit]
  | cons a l ih => simp [credit, ih, Nat.add_assoc]

private theorem rev (l : List Nat) : credit l.reverse = credit l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.reverse_cons, cat, ih, credit, Nat.add_comm]

theorem outside (p : List Nat) (sym : p = p.reverse) (k : Nat) (hk : k+k ≤ p.length) :
    2 * credit (p.take k) ≤ credit p := by
  have endeq : p.drop (p.length-k) = (p.take k).reverse := by
    rw [List.reverse_take]
    exact congrArg (List.drop (p.length-k)) sym
  have base := congrArg credit (List.take_append_drop k p)
  have rest := congrArg credit (List.take_append_drop (p.length-k-k) (p.drop k))
  rw [cat] at base
  rw [cat, List.drop_drop, show k+(p.length-k-k) = p.length-k by omega, endeq, rev] at rest
  omega

end EnergyBarrier

/-- A genuine predecessor and a partial exterior suffice to certify the successor.
    No sharing of an unconstrained interior between different paths is assumed. -/
theorem decimal_energy_barrier (n k : Nat) (hn : 0 < n)
    (hk : k+k ≤ (digits 10 (reverseAdd n)).length) :
    admits (reverseAdd n) k = true ∧
    (20 * (digits 10 (reverseAdd n)).length <
        2 * credit ((pairs (digits 10 (reverseAdd n))).take k) →
     9 * mirrorMass (reverseAdd n) < mirrorEnergy (reverseAdd n)) := by
  refine ⟨necessary n k hn, ?_⟩
  have hpos : 0 < reverseAdd n := by unfold reverseAdd; omega
  obtain ⟨_,_,sym,_⟩ := real_run (reverseAdd n) hpos
  have b := outside _ ((symmetric_iff _).mpr sym) k (by simpa)
  have e := identity (pairs (digits 10 (reverseAdd n)))
  rw [pairs_length] at e
  unfold mirrorMass mirrorEnergy
  omega

namespace EnergyBarrier

private theorem prefix_eq (p : List Nat) (k : Nat) (h : k ≤ p.length) :
    view p k = p.take k := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left h]
  · intro i hi hi'
    rw [← get _ _ hi, view_digit p (by simpa using hi), List.getElem_take,
        get _ _ (by rw [view_len] at hi; omega)]

/-- Whether a partial mirror-sum prefix excludes low energy for either inward carry. -/
def protects (n k : Nat) : Prop :=
  let p := pairs (digits 10 n)
  0 < k ∧ k+k ≤ p.length ∧
    ∀ u : Nat, u ≤ 1 → 20 * (p.length + 1) < 2 * credit (project (view p k) u)

theorem protected_step (n k : Nat) (hn : 0 < n) (cert : protects n k) :
    9 * mirrorMass (reverseAdd n) < mirrorEnergy (reverseAdd n) := by
  obtain ⟨⟨r⟩, _, sym, _⟩ := real_run n hn
  rcases cert with ⟨pos, width, bound⟩
  have len := r.size
  have bit := r.bit (pairs (digits 10 n)).length
  have edge := project_law r sym k pos (by omega)
  unfold options at edge
  obtain ⟨u,hu,_⟩ := List.mem_map.mp edge
  obtain ⟨hu,eq⟩ := List.mem_filter.mp hu
  have good := bound u (by simp at hu; omega)
  rw [beq_iff_eq.mp eq, prefix_eq _ k (by rw [pairs_length]; omega)] at good
  exact (decimal_energy_barrier n k hn (by omega)).2 (by omega)

end EnergyBarrier
open EnergyBarrier

/-- The entire tail would follow from sufficiently strong outer-column certificates. -/
theorem decimal_energy_exterior
    (cert : ∀ t : Nat, 260 ≤ t → ∃ k, protects (decimalOrbit 196 t) k) :
    ∀ t : Nat, 0 < t → ¬ IsPalindrome 10 (decimalOrbit 196 t) := by
  apply decimal_energy_reduction
  rintro (_ | t) ht
  · omega
  obtain ⟨k,h⟩ := cert t (by omega)
  have pos (j : Nat) : 0 < decimalOrbit 196 j := by
    induction j with
    | zero => decide
    | succ j ih => rw [decimalOrbit, reverseAdd]; omega
  exact protected_step _ k (pos t) h

end Continuum
