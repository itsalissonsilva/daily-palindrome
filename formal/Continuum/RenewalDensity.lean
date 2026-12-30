import Continuum.BoxRenewal

namespace Continuum
open RA Rooted EnergySearch FoldInverse BoxRules BoxRenewal

namespace BoxRenewal

def paying : List Box → Nat
  | [] => 0
  | x::xs => (if fee x = 0 then 0 else 1) + paying xs

theorem maximum {x : List Box} {p : List Nat} (h : Bound x p)
    (small : ∀ i < p.length, digit p i ≤ 18) :
    floorCredit x ≤ 182 * paying x := by
  induction x generalizing p with
  | nil => simp [floorCredit]
  | cons v vs ih =>
    cases p with
    | nil => have := h.len; simp at this
    | cons q qs =>
      obtain ⟨a,b⟩ := peel h
      have r := ih b (fun i hi => small (i+1) (by simp [hi]))
      have m : q ≤ 18 := small 0 (by simp)
      have := Nat.mul_le_mul_right q m
      have := floor_cost a
      rw [floorCredit,paying]
      split <;> omega

/-- The checkpoints of a closed cover occur arbitrarily far along
    the same orbit, even when successive jumps have different lengths. -/
theorem late {C : List Box → Prop} (inv : closed C) (b m : Nat)
    (pos : 0 < m) (start : BoxRenewal.admits C m) :
    ∃ t ≥ b, BoxRenewal.admits C (decimalOrbit m t) := by
  induction b with
  | zero => exact ⟨0,Nat.zero_le _,start⟩
  | succ b ih =>
    obtain ⟨t,le,x,c,h⟩ := ih
    obtain ⟨k,r,ok,z⟩ := inv x c
    have a := span m t pos
    have e := z _ (span _ k a.1).1 (reach a.1 h ok (Nat.le_add_right _ _))
    have join (n i j : Nat) : decimalOrbit (decimalOrbit n i) j = decimalOrbit n (i+j) := by
      induction j with
      | zero => rfl
      | succ j hj => exact congrArg reverseAdd hj
    rw [join,join] at e
    exact ⟨_,by omega,e⟩

end BoxRenewal

theorem decimal_renewal_density {C : List Box → Prop} {m : Nat}
    (pos : 0 < m) (start : BoxRenewal.admits C m) (inv : closed C) (b : Nat) :
    ∃ t x, C x ∧ Bound x (row (decimalOrbit m t)) ∧ b ≤ x.length ∧
      20*x.length < 182*paying x := by
  obtain ⟨t,le,x,c,h⟩ := late inv (4*b+4) m pos start
  have a := span m t pos
  have len : x.length = width (decimalOrbit m t) := h.len.trans (pairs_length _)
  have hi := bounds (outer (decimalOrbit m t))
  dsimp only at a
  refine ⟨t,x,c,h,by omega,?_⟩
  obtain ⟨k,r,ok,_⟩ := inv x c
  have pd : paid x = true := by
    cases d : k+r <;> rw [d,pass] at ok
    · exact ok
    · simp only [Bool.and_eq_true] at ok
      exact ok.1.1
  rw [paid,decide_eq_true_eq] at pd
  exact Nat.lt_of_lt_of_le pd (maximum h (fun i lt => ((real_run _ a.1).2.1 i lt).1))

end Continuum
