import Continuum.CarryReset

namespace Continuum
open RA Inherit EnergySearch Reset Deficit Renewal SplitBound

namespace Trail

theorem actual {t : Nat} {v : List Nat} (p : v <+: FoldInverse.row (state t))
    (b : bounded v) (nz : cut v v.length ≠ 0) :
    hi v 0 v.length + width (state t) = width (state (t+1)) := by
  obtain ⟨⟨r⟩,_,sym,_⟩ := real_run (state t) (span 196 t (by decide)).1
  unfold FoldInverse.row at p
  generalize hp : pairs (digits 10 (state t)) = w at p r sym
  have len := p.length_le
  let d := w.length-v.length
  have h (i : Nat) (le : i ≤ v.length) : hi v (r.c d) i = r.c (d+i) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have lt : v.length-1-i < v.length := by omega
      have e : digit v (v.length-1-i) = digit w (d+i) := by
        rw [get _ _ lt,p.getElem lt,← get _ _ (Nat.lt_of_lt_of_le lt len),
          sym _ (by omega),show w.length-1-(v.length-1-i) = d+i by unfold d; omega]
      change (digit v (v.length-1-i) + hi v (r.c d) i)/10 = _
      rw [e,ih (by omega), ← Nat.add_assoc]
      have c := r.col (d+i) (by unfold d; omega)
      have := r.bound (d+i) (by unfold d; omega)
      omega
  have e := h v.length (by omega)
  rw [show d+v.length = w.length by unfold d; omega] at e
  have eq : hi v 0 v.length = hi v (r.c d) v.length := by
    have := r.bit d
    rcases (show r.c d = 0 ∨ r.c d = 1 by omega) with u | u
    · rw [u]
    rw [u]
    have := spec v v.length
    exact after v b _ (by unfold nines; omega) (by omega)
  have wlen : w.length = width (state t) := by rw [← hp, pairs_length]; rfl
  have s : width (state (t+1)) = w.length + r.c w.length := r.size
  omega

def counted (j : Nat) : Nat → Nat
  | 0 => 0
  | d+1 => counted j d + nines (ray j d)

theorem length (j d : Nat) : (ray j d).length =
    rad j + width (state (j+d)) - (width (state j) + d + counted j d) := by
  induction d with
  | zero =>
    rw [ray,front,List.length_take,FoldInverse.row,pairs_length,counted,Nat.add_zero]
    unfold rad width
    omega
  | succ d ih =>
    have s := widths (j+d)
    have spec' := spec (ray j d) (ray j d).length
    have p : ray j d <+: FoldInverse.row (state (j+d)) :=
      (terminal j d).trans (List.take_prefix _ _)
    rw [ray,decimal_carry_reset _ (bound _ _),counted,show j+d.succ = j+d+1 by omega]
    unfold nines
    split
    · omega
    · have := actual p (bound _ _) (by assumption)
      omega

theorem saturation (t d : Nat) (le : d ≤ t) :
    extra t d = min (counted (t-d) d)
      (rad (t-d) + width (state t) - (d+width (state (t-d)))) := by
  unfold extra
  rw [length,Nat.sub_add_cancel le]
  omega

end Trail
open Trail

/-- No positivity or survival assumption is needed. Even collapse to an
    empty prefix cannot make the clipped expression pass spuriously. -/
theorem decimal_retention_iff (t : Nat) (ht : 2000 ≤ t) :
    2*extra t (needed t) ≤ needed t ↔
    2*counted (t-needed t) (needed t) ≤ needed t := by
  have le : needed t ≤ t := by unfold needed; omega
  rw [saturation _ _ le]
  have r : 89*needed t ≤ t+199 := by unfold needed; omega
  have a := decimal_energy_age t (by omega)
  have b := decimal_energy_age (t-needed t) (by omega)
  have span' := (span _ (needed t) (span 196 (t-needed t) (by decide)).1).2.2
  rw [shift,Nat.sub_add_cancel le] at span'
  have := (bounds (outer (decimalOrbit 196 t))).2
  unfold rad state
  omega

end Continuum
