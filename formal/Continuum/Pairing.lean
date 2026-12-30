import Continuum.Compensation
namespace Continuum
open RA EnergySearch EnergyBarrier Inherit Rooted Residual Compensation SwitchCredit

namespace Pairing

def dist (a b : Nat) := a-b+(b-a)
def chord (d : Nat) := 3*d+6*(d-3)+6*(d-6)
def mass (a b : Nat) := 2*(unitCost a+unitCost b)+9*(a+b)
def spread (a b : Nat) := dist a b * dist a b

theorem cell (a b : Nat) (ha : a < 10) (hb : b < 10) :
    mass a b = unitCost (a+b)+60+spread a b ∧
    spread a b ≤ chord (dist a b) ∧ chord (dist a b) ≤ spread a b+2 := by
  have tab : (List.range 10).all (fun x => (List.range 10).all (fun y => decide
      (mass x y = unitCost (x+y)+60+spread x y ∧
       spread x y ≤ chord (dist x y) ∧ chord (dist x y) ≤ spread x y+2))) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp tab a
    (List.mem_range.mpr ha)) b (List.mem_range.mpr hb))

def acc (f : Nat → Nat → Nat) (y : List Nat) (k : Nat) :=
  ((List.range k).map fun i => f (digit y i) (digit y (y.length-1-i))).sum
def upper (a b : Nat) := chord (dist a b)

theorem collect (y : List Nat) (v : Valid y) (k : Nat) (hk : k ≤ y.length) :
    acc mass y k = credit ((pairs y).take k)+60*k+acc spread y k ∧
    acc spread y k ≤ acc upper y k ∧ acc upper y k ≤ acc spread y k+2*k := by
  induction k with
  | zero => simp [credit,acc]
  | succ k ih =>
    have prev := ih (by omega)
    have lt : k < y.length := by omega
    have h := cell _ _ (v k lt).1 (v (y.length-1-k) (by omega)).1
    have hp : k < (pairs y).length := by simpa using lt
    have e := pair_at y k lt
    rw [get _ _ hp] at e
    rw [List.take_add_one,List.getElem?_eq_getElem hp,Option.toList_some,push,e]
    unfold acc upper at prev ⊢
    simp only [List.range_succ,List.map_append,List.map_singleton,List.sum_append,List.sum_singleton]
    omega

def emitted (i : Nat) := addCols (replay i) 0
def cut (i : Nat) := 38*(emitted i).length/100
def M (i : Nat) := acc mass (emitted i) (cut i)
def V (i : Nat) := acc spread (emitted i) (cut i)
def U (i : Nat) := acc upper (emitted i) (cut i)

theorem linked (i : Nat) :
    M i = credit (portion (replay (i+1)))+60*cut i+V i ∧
    V i ≤ U i ∧ U i ≤ V i+2*cut i := by
  have good : Good (replay i) := by
    rw [replay_eq]
    exact (real_run _ (span 196 _ (by decide)).1).2.1
  have v : Valid (emitted i) := (run _ 0 good (by decide)).valid
  have h := collect _ v (cut i) (by unfold cut; omega)
  have len : (replay (i+1)).length = (emitted i).length := pairs_length _
  unfold portion
  rw [len]
  exact h

def load (i : Nat) := 60*cut i + V i + 10*(replay (i+1)).length
def exactValue (i : Nat) := score (portion (replay i)) + missing (portion (replay i))

theorem value_eq (i : Nat) : exactValue i = credit (portion (replay i)) :=
  (exact_score _ (root_bound i)).symm

end Pairing
open Pairing

/-- The change in exterior surplus uses both actual output widths. -/
theorem decimal_two_step_transfer (i : Nat) :
    exactValue (i+2) + 10*(replay (i+1)).length + load (i+1) + M i =
    exactValue (i+1) + 10*(replay (i+2)).length + load i + M (i+1) := by
  rw [value_eq,value_eq]
  have h := (linked i).1
  have j := (linked (i+1)).1
  unfold load
  rw [show i+2 = i+1+1 by omega]
  omega

end Continuum
