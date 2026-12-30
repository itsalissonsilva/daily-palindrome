import Continuum.Spread
import Continuum.BoxTransport

namespace Continuum
open RA EnergySearch FoldInverse BoxRules
namespace NoHull

def diam (x : Box) := x.2-x.1
def size (xs : List Box) (i : Nat) := diam (xs[i]?.getD (0,0))

theorem at_size (xs : List Box) (i : Nat) (hi : i < xs.length) :
    size xs i = diam xs[i] := by simp [size,hi]

theorem emitted {xs : List Box} {p : List Nat} {c : Box} {a : Nat}
    (h : Bound xs p) (b : has c a) (i : Nat) (lt : i < xs.length) :
    min 9 (size xs i) ≤ size (emit xs c) i := by
  induction xs generalizing i p c a with
  | nil => simp at lt
  | cons x xs ih =>
    cases p with
    | nil => have := h.len; simp at this
    | cons q ps =>
      obtain ⟨u,t⟩ := peel h
      rw [emit]
      cases i with
      | zero =>
        simp only [size,List.getElem?_cons_zero,Option.getD_some,diam]
        unfold out
        split <;> simp only [plus,has] at * <;> omega
      | succ i =>
        have ok : has (carry (plus x c)) ((q+a)/10) := by
          simp only [plus,carry,has] at u b ⊢
          omega
        exact ih t ok i (by simpa using lt)

theorem folded {y : List Box} {p : List Nat} (h : Bound y p)
    (i : Nat) (lt : i < y.length) :
    size (fold y) i = size y i + size y (y.length-1-i) := by
  have := h.len
  have a := h.get i (by omega)
  have b := h.get (y.length-1-i) (by omega)
  rw [at_size _ _ (by simpa [fold]),at_size y i lt,at_size y _ (by omega)]
  simp only [has,fold,List.getElem_zipWith,List.getElem_reverse,diam,plus] at *
  omega

theorem cap (xs : List Box) (valid : ∀ x ∈ xs, x.1 ≤ x.2 ∧ x.2 ≤ 18)
    (l r : Nat) (order : l ≤ r) (room : r ≤ xs.length)
    (full : ∀ i, l ≤ i → i < r → 18 ≤ size xs i) :
    floorCredit xs ≤ 182*(xs.length-(r-l)) := by
  induction xs generalizing l r with
  | nil => simp [floorCredit]
  | cons x xs ih =>
    have b := valid x (by simp)
    have v : ∀ z ∈ xs, z.1 ≤ z.2 ∧ z.2 ≤ 18 := fun z hz => valid z (by simp [hz])
    have c := ih v (l-1) (r-1) (by omega) (by simp at room; omega)
      (fun i lo hi => full (i+1) (by omega) (by omega))
    rw [floorCredit,List.length_cons]
    have f : fee x ≤ 182 := by
      have t := floor_cost (show has x x.2 from ⟨b.1,Nat.le_refl _⟩)
      have := Nat.mul_le_mul_right x.2 b.2
      omega
    by_cases e : l = 0 ∧ 0 < r
    · have z := full 0 (by omega) (by omega)
      simp [size,diam] at z
      have x1 : x.1 = 0 := by omega
      have x2 : x.2 = 18 := by omega
      have zero : fee x = 0 := by simp [fee,x1,x2]
      omega
    rw [List.length_cons] at room
    omega

/-- Independent boxes at every time. The diameter condition permits
    widening after a step. Narrowing by splitting requires a new proof. -/
structure Envelope (n : Nat) (xs : Nat → List Box) : Prop where
  pos : 0 < n
  bounds : ∀ t, Bound (xs t) (row (decimalOrbit n t))
  valid : ∀ t, ∀ x ∈ xs t, x.1 ≤ x.2 ∧ x.2 ≤ 18
  sym : ∀ t i, i < (xs t).length → size (xs t) i = size (xs t) ((xs t).length-1-i)
  single : ∀ t, settled (xs t) (0,0) = true
  widen : ∀ t i, i < (xs (t+1)).length → size (BoxRules.next (xs t)) i ≤ size (xs (t+1)) i

theorem growth {n : Nat} {xs : Nat → List Box} (e : Envelope n xs) :
    Spreads (fun t => (xs t).length) (fun t => size (xs t)) := by
  have len (t : Nat) : (xs t).length = width (decimalOrbit n t) :=
    (e.bounds t).len.trans (pairs_length _)
  have sizes (t : Nat) :
      2*(xs t).length ≤ 2*width n+t+3 ∧ 4*width n+t ≤ 4*(xs t).length+4 := by
    have st := span n t e.pos
    have := bounds (outer (decimalOrbit n t))
    rw [len]
    dsimp only at st
    omega
  have move (t : Nat) :
      (xs t).length ≤ (xs (t+1)).length ∧ (xs (t+1)).length ≤ (xs t).length+1 := by
    obtain ⟨⟨r⟩,_⟩ := real_run _ (span n t e.pos).1
    have l := r.size
    have bit := r.bit (pairs (digits 10 (decimalOrbit n t))).length
    rw [pairs_length] at l bit
    rw [len,len,decimalOrbit]
    unfold width
    omega
  have law (t i : Nat) (hi : i < (xs t).length) :
      let g := (xs (t+1)).length-(xs t).length
      min 9 (size (xs t) i) ≤ size (xs (t+1)) i ∧
      min 9 (size (xs t) i) ≤ size (xs (t+1)) (i+g) ∧
      (g = 0 → 2*min 9 (size (xs t) i) ≤ size (xs (t+1)) i) := by
    let y := emit (xs t) (0,0)
    have b : has (0,0) 0 := ⟨Nat.le_refl _,Nat.le_refl _⟩
    have bd : Bound y (addCols (row (decimalOrbit n t)) 0) := send (e.bounds t) b (e.single t)
    have yl : y.length = (xs (t+1)).length := by
      have x := (next_real (span n t e.pos).1 (e.bounds t) (e.single t)).len
      have hx : (BoxRules.next (xs t)).length = y.length := by simp [BoxRules.next,fold,y]
      exact hx.symm.trans (x.trans (e.bounds (t+1)).len.symm)
    have delta := move t
    let j := (xs (t+1)).length-(xs t).length+i
    have l := emitted (e.bounds t) b i hi
    have r := emitted (e.bounds t) b ((xs t).length-1-i) (by omega)
    rw [← e.sym _ i hi] at r
    have both (k : Nat) (lt : k < y.length) :
        size y k + size y (y.length-1-k) ≤ size (xs (t+1)) k :=
      by rw [← folded bd k lt]; exact e.widen t k (by omega)
    have bi := both i (by omega)
    have bj := both j (by unfold j; omega)
    rw [show y.length-1-j = (xs t).length-1-i by unfold j; omega] at bj
    change _ ≤ size y i at l
    change _ ≤ size y ((xs t).length-1-i) at r
    dsimp only
    refine ⟨by omega,by rw [Nat.add_comm i]; unfold j at bj; omega,?_⟩
    intro z
    rw [show y.length-1-i = (xs t).length-1-i by omega] at bi
    omega
  refine ⟨move,?_,?_,fun t i hi => (law t i hi).1,
    fun t i hi => (law t i hi).2.1,fun t i hi eq => (law t i hi).2.2 (by simp [eq])⟩
  · intro b
    have := sizes (4*b+4)
    exact ⟨4*b+4,by omega,by omega⟩
  · intro b
    apply Classical.byContradiction
    intro none
    have lower (j : Nat) : j ≤ (xs (b+j)).length := by
      induction j with
      | zero => exact Nat.zero_le _
      | succ j ih =>
        have ne : (xs (b+j+1)).length ≠ (xs (b+j)).length :=
          fun h => none ⟨b+j,by omega,h⟩
        have := move (b+j)
        rw [show b+j.succ = b+j+1 by omega]
        omega
    have := lower (2*width n+b+4)
    have := sizes (b+(2*width n+b+4))
    omega

end NoHull
open NoHull

theorem decimal_no_hull_renewal {n : Nat} {xs : Nat → List Box}
    (e : Envelope n xs) {s i : Nat} (fit : i < (xs s).length)
    (uncertain : 0 < size (xs s) i) :
    ∃ t ≥ s, paid (xs t) = false := by
  obtain ⟨t,l,r,le,lr,room,hot,limit⟩ := decimal_spread_limit (growth e) fit uncertain
  have small := cap (xs t) (e.valid t) l r lr room hot
  exact ⟨t,le,decide_eq_false (Nat.not_lt_of_ge (Nat.le_trans small limit))⟩

end Continuum
