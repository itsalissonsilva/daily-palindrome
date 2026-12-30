import Continuum.EnergyAge

namespace Continuum
open RA EnergySearch EnergyBarrier
namespace CreditSearch

def matchesRow (n : Nat) (w : List Nat) (cap : Nat) : Prop :=
  0 < n ∧ width n ≤ cap ∧ w.length+w.length ≤ width n ∧
  (pairs (digits 10 n)).take w.length = w

/-- A finite backward exclusion proof. Depth counts additions remaining until
    the proposed nonpositive row. Trimming forgets information and is safe. -/
inductive Excludes : List Nat → Nat → Nat → Prop
  | terminal {w cap} (over : 10*cap < credit w) : Excludes w cap 0
  | trim {w : List Nat} {cap d k} (proof : Excludes (w.take k) cap d) : Excludes w cap d
  | both {w : List Nat} {cap d} (pos : 0 < w.length)
      (zero : Excludes (project w 0) (cap+1) d)
      (one : Excludes (project w 1) (cap+1) d) : Excludes w cap (d+1)

private theorem truncate {n w cap} (h : matchesRow n w cap) (k : Nat) :
    matchesRow n (w.take k) cap := by
  obtain ⟨a,b,c,e⟩ := h
  refine ⟨a,b,by rw [List.length_take]; omega, ?_⟩
  rw [List.length_take]
  have eq := congrArg (List.take k) e
  rw [List.take_take] at eq
  exact eq

private theorem asTake (p : List Nat) (k : Nat) (h : k ≤ p.length) : view p k = p.take k := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left h]
  · intro i hi hi'
    rw [← get _ _ hi, view_digit p (by simpa using hi), List.getElem_take,
        get _ _ (by rw [view_len] at hi; omega)]

private theorem nextRow {n w cap} (h : matchesRow n w cap) (hk : 0 < w.length) :
    ∃ u : Nat, u ≤ 1 ∧ matchesRow (reverseAdd n) (project w u) (cap+1) := by
  obtain ⟨pos,le,len,e⟩ := h
  unfold width at le len
  obtain ⟨⟨r⟩,_,sym,_⟩ := real_run _ pos
  have sz := r.size
  have bit := r.bit (pairs (digits 10 n)).length
  rw [pairs_length] at sz bit
  have law := project_law r sym w.length hk (by rw [pairs_length]; omega)
  unfold options at law
  obtain ⟨u,hu,_⟩ := List.mem_map.mp law
  obtain ⟨mem,eq⟩ := List.mem_filter.mp hu
  have out := beq_iff_eq.mp eq
  rw [asTake _ _ (by rw [pairs_length]; omega), e,
      asTake _ _ (by rw [pairs_length]; omega)] at out
  have same : (project w u).length = w.length := by simp [project]
  refine ⟨u, by simp at mem; omega, by unfold reverseAdd; omega, ?_, ?_, ?_⟩
  · unfold width; omega
  · unfold width; omega
  · rw [same]; exact out.symm

private theorem step_shift (n i : Nat) :
    decimalOrbit (reverseAdd n) i = decimalOrbit n (i+1) := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg reverseAdd ih

theorem sound {w cap d} (proof : Excludes w cap d) {n} (h : matchesRow n w cap) :
    9 * mirrorMass (decimalOrbit n d) < mirrorEnergy (decimalOrbit n d) := by
  induction proof generalizing n with
  | @terminal w cap over =>
    obtain ⟨pos,le,len,e⟩ := h
    obtain ⟨_,_,sym,_⟩ := real_run _ pos
    unfold width at le len
    have a := outside _ ((symmetric_iff _).mpr sym) w.length (by simpa)
    rw [e] at a
    have b := identity (pairs (digits 10 n))
    rw [pairs_length] at b
    rw [decimalOrbit]
    unfold mirrorMass mirrorEnergy
    omega
  | @trim w cap d k _ ih => exact ih (truncate h k)
  | @both w cap d hk _ _ ih0 ih1 =>
    obtain ⟨u,b,hu⟩ := nextRow h hk
    rw [← step_shift]
    rcases (show u = 0 ∨ u = 1 by omega) with rfl | rfl
    · exact ih0 hu
    · exact ih1 hu

/-- A checkpoint covers every offset to the indicated horizon. -/
def covers (t horizon : Nat) : Prop :=
  ∀ d, 0 < d → d ≤ horizon → ∃ w cap,
    matchesRow (decimalOrbit 196 t) w cap ∧ Excludes w cap d

end CreditSearch
open CreditSearch

/-- Induction by blocks. The checkpoint certificates are hypotheses. -/
theorem decimal_backward_blocks
    (check : Nat → Nat) (start : check 0 = 260)
    (grow : ∀ i, check i < check (i+1))
    (cert : ∀ i, covers (check i) (check (i+1) - check i)) :
    ∀ t, 261 ≤ t → 9 * mirrorMass (decimalOrbit 196 t) < mirrorEnergy (decimalOrbit 196 t) := by
  have coverTo (i : Nat) : i ≤ check i ∧ ∀ t, 261 ≤ t → t ≤ check i →
      9 * mirrorMass (decimalOrbit 196 t) < mirrorEnergy (decimalOrbit 196 t) := by
    induction i with
    | zero => rw [start]; constructor <;> intros <;> omega
    | succ i ih =>
      have g := grow i
      refine ⟨by omega, ?_⟩
      intro t lo hi
      by_cases early : t ≤ check i
      · exact ih.2 t lo early
      obtain ⟨w,cap,m,p⟩ := cert i (t-check i) (by omega) (by omega)
      have a := sound p m
      rw [shift, show check i + (t-check i) = t by omega] at a
      exact a
  intro t ht
  exact (coverTo t).2 t ht (coverTo t).1

end Continuum
