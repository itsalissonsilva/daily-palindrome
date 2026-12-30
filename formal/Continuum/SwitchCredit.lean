import Continuum.Transport

namespace Continuum
open RA EnergyBarrier EnergySearch Inherit Residual

namespace SwitchCredit

def unitCost (q : Nat) := q*q+20-9*q
def changeBit (a b : Nat) := if a = b then 0 else 1
def refund (a b y : Nat) := if a = b then 0 else if a = 0 then 2*y else 2*(9-y)

theorem local_eq (q a b y : Nat) (ha : a ≤ 1) (hb : b ≤ 1) (hy : y < 10)
    (col : q+a=y+10*b) :
    unitCost q + 8*changeBit a b =
      18*(q-9) + unitCost y + refund a b y := by
  have h : (List.range 4).all (fun e => (List.range 10).all (fun z =>
      let i := e%2
      let j := e/2
      let u := z+10*j-i
      decide (i ≤ z+10*j → unitCost u + 8*changeBit i j =
        18*(u-9) + unitCost z + refund i j z))) = true := by decide +kernel
  have v := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h (a+2*b)
    (List.mem_range.mpr (by omega))) y (List.mem_range.mpr hy))
  -- Resolve the two carry bits encoded by e.
  rw [show (a+2*b)%2 = a by omega, show (a+2*b)/2 = b by omega,
      show y+10*b-a = q by omega] at v
  exact v (by omega)

def switches {p y : List Nat} (r : Run p y 0) (k : Nat) :=
  ((List.range k).map fun i => changeBit (r.c i) (r.c (i+1))).sum

def refunds {p y : List Nat} (r : Run p y 0) (k : Nat) :=
  ((List.range k).map fun i => refund (r.c i) (r.c (i+1)) (digit y i)).sum

theorem push (p : List Nat) (q : Nat) : credit (p ++ [q]) = credit p + unitCost q := by
  induction p with
  | nil => simp [credit,unitCost]
  | cons a l ih => simp [credit,ih,Nat.add_assoc]

theorem total_eq {p y : List Nat} (r : Run p y 0) (k : Nat) (hk : k ≤ p.length) :
    credit (p.take k) + 8*switches r k =
    18*excess (p.take k) + credit (y.take k) + refunds r k := by
  induction k with
  | zero => simp [credit,switches,excess,refunds]
  | succ k ih =>
    have hp : k < p.length := by omega
    have hy : k < y.length := by have := r.size; omega
    have prev := ih (by omega)
    have col := local_eq _ _ _ _ (r.bit k) (r.bit (k+1)) (by have := r.bound k hp; omega) (r.col k hp)
    rw [get p _ hp, get y _ hy] at col
    unfold switches refunds excess at prev ⊢
    rw [List.take_add_one (l := p), List.take_add_one (l := y), List.getElem?_eq_getElem hp,
        List.getElem?_eq_getElem hy, Option.toList_some, Option.toList_some, push, push, List.range_succ]
    simp only [List.map_append,List.map_singleton,List.sum_append,List.sum_singleton,get y k hy]
    omega

end SwitchCredit
open SwitchCredit

theorem decimal_switch_floor (t : Nat) :
    ∃ r : Run (FoldInverse.row (state t)) (digits 10 (state (t+1))) 0,
      ∀ k ≤ width (state t),
        18*((List.range k).map (Transport.payment r)).sum +
          credit ((digits 10 (state (t+1))).take k) ≤
        credit ((FoldInverse.row (state t)).take k) + 8*switches r k := by
  obtain ⟨r,hr⟩ := decimal_carry_payment t
  refine ⟨r,fun k hk => ?_⟩
  rw [← hr k hk,total_eq r k (by simpa [width,state,FoldInverse.row] using hk)]
  omega

end Continuum
