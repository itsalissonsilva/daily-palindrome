import Continuum.SparseRenewal

namespace Continuum
open RA EnergyBarrier EnergySearch
namespace Inherit

def bounded (p : List Nat) := ∀ i < p.length, digit p i ≤ 18

theorem credit_le {v w : List Nat} (h : v <+: w) : credit v ≤ credit w := by
  obtain ⟨s,rfl⟩ := h
  induction v with
  | nil => simp [credit]
  | cons a v ih =>
    simp only [List.cons_append, credit]
    omega

theorem restrict {v w : List Nat} (p : v <+: w) (b : bounded w) (u : Nat) (bit : u ≤ 1) :
    ∃ a, a ≤ 1 ∧ project v a <+: project w u := by
  have len := p.length_le
  have eq (i : Nat) (h : i < v.length) : digit v i = digit w i := by
    rw [get _ _ h, get _ _ (by omega), p.getElem h]
  let d := w.length - v.length
  let a := hi w u d
  have carry : ∀ j ≤ w.length, hi w u j ≤ 1 := by
    intro j
    induction j with
    | zero => exact fun _ => bit
    | succ j ih =>
      intro h
      change (digit w (w.length-1-j) + hi w u j)/10 ≤ 1
      have := b (w.length-1-j) (by omega)
      have := ih (by omega)
      omega
  have low : ∀ j ≤ v.length, lo v j = lo w j := by
    intro j
    induction j with
    | zero => exact fun _ => rfl
    | succ j ih =>
      intro h
      change (digit v j + lo v j)/10 = (digit w j + lo w j)/10
      rw [eq j h, ih (by omega)]
  have high : ∀ j ≤ v.length, hi v a j = hi w u (d+j) := by
    intro j
    induction j with
    | zero => exact fun _ => rfl
    | succ j ih =>
      intro h
      change (digit v (v.length-1-j) + hi v a j)/10 =
        (digit w (w.length-1-(d+j)) + hi w u (d+j))/10
      rw [eq _ (by omega), ih (by omega), show v.length-1-j = w.length-1-(d+j) by unfold d; omega]
  have head := high v.length (by omega)
  rw [show d+v.length = w.length by unfold d; omega] at head
  have tops (i : Nat) (h : i < v.length) : top v a i = top w u i := by
    rw [top,top,eq i h, high _ (by omega), show d+(v.length-1-i) = w.length-1-i by unfold d; omega]
  refine ⟨a,carry d (by unfold d; omega), List.prefix_iff_getElem.mpr ⟨by simpa [project],?_⟩⟩
  intro i h
  have h' : i < v.length := by simpa [project] using h
  simp only [project, List.getElem_map, List.getElem_range, eq i h', low i (by omega),
    head, tops i h', tops (i-1) (by omega)]

theorem left (w : List Nat) (u : Nat) (hu : u ≤ 1) : Probe.next w <+: project w u := by
  unfold Probe.next
  rcases (show u = 0 ∨ u = 1 by omega) with rfl | rfl
  · exact List.take_prefix _ _
  · rw [Probe.same]; exact List.take_prefix _ _

private theorem agreement {v a b : List Nat} (x : v <+: a) (y : v <+: b) :
    v.length ≤ Probe.agree a b := by
  obtain ⟨s,rfl⟩ := x
  obtain ⟨t,rfl⟩ := y
  induction v with
  | nil => simp
  | cons u v ih => simpa [Probe.agree] using ih

theorem monotone {v w : List Nat} (p : v <+: w) (b : bounded w) :
    Probe.next v <+: Probe.next w := by
  have h (u : Nat) (hu : u ≤ 1) : Probe.next v <+: project w u := by
    obtain ⟨a,h,e⟩ := restrict p b u hu
    exact (left v a h).trans e
  have le := agreement (h 0 (by decide)) (h 1 (by decide))
  apply List.prefix_iff_eq_take.mpr
  conv => rhs; arg 2; unfold Probe.next
  rw [List.take_take, Nat.min_eq_left le]
  exact List.prefix_iff_eq_take.mp (h 0 (by decide))

theorem bound_next (w : List Nat) : bounded (Probe.next w) := by
  intro i hi
  have p := left w 0 (by decide)
  rw [get _ _ hi, p.getElem hi]
  simp only [project, List.getElem_map, List.getElem_range, top]
  split
  · omega
  split <;> omega

theorem pass_more {v w : List Nat} {c C h : Nat}
    (p : v <+: w) (b : bounded w) (cap : c ≤ C) (ok : Probe.pass h v C = true) :
    Probe.pass h w c = true := by
  induction h generalizing v w c C with
  | zero => rfl
  | succ h ih =>
    rw [Probe.pass, Bool.and_eq_true, decide_eq_true_eq] at ok ⊢
    have m := monotone p b
    have := credit_le m
    have := p.length_le
    exact ⟨⟨by omega,by omega⟩,ih m (bound_next w) (by omega) ok.2⟩

def state (t : Nat) := decimalOrbit 196 t
def rad (t : Nat) := 9*width (state t)/20
def front (t : Nat) := (FoldInverse.row (state t)).take (rad t)

theorem front_bound (t : Nat) : bounded (front t) := by
  intro i hi
  have p : front t <+: pairs (digits 10 (state t)) := List.take_prefix _ _
  have h := (real_run (state t) (span 196 t (by decide)).1).2.1 i (Nat.lt_of_lt_of_le hi p.length_le)
  rw [get _ _ hi, p.getElem hi, ← get _ _ (Nat.lt_of_lt_of_le hi p.length_le)]
  exact h.1

theorem widths (t : Nat) : width (state t) ≤ width (state (t+1)) ∧
    width (state (t+1)) ≤ width (state t)+1 := by
  obtain ⟨⟨r⟩,_⟩ := real_run (state t) (span 196 t (by decide)).1
  have a := r.size
  have b := r.bit (pairs (digits 10 (state t))).length
  rw [pairs_length] at a b
  change (digits 10 (state t)).length ≤ (digits 10 (reverseAdd (state t))).length ∧
    (digits 10 (reverseAdd (state t))).length ≤ (digits 10 (state t)).length + 1
  omega

theorem front_step (t : Nat) : Probe.next (front t) <+: front (t+1) := by
  have sz := widths t
  have k : rad t ≤ rad (t+1) := by unfold rad; omega
  obtain ⟨⟨r⟩,_,sym,pos⟩ := real_run (state t) (span 196 t (by decide)).1
  by_cases h : rad t = 0
  · simp [front,h,Probe.next,project]
  have law := project_law r sym (rad t) (by omega) (by
    rw [pairs_length] at pos ⊢; unfold rad width; omega)
  obtain ⟨u,hu,_⟩ := List.mem_map.mp law
  obtain ⟨bit,eq⟩ := List.mem_filter.mp hu
  have out := beq_iff_eq.mp eq
  have take (l : List Nat) (i : Nat) (le : i ≤ l.length) : view l i = l.take i := by
    apply List.ext_getElem
    · simp [Nat.min_eq_left le]
    intro j hj hj'
    rw [← get _ _ hj, view_digit l (by simpa using hj), List.getElem_take,
      get _ _ (by rw [view_len] at hj; omega)]
  change project (view _ _) u = view (FoldInverse.row (state (t+1))) (rad t) at out
  rw [take _ _ (by rw [pairs_length]; unfold rad width; omega),
      take _ _ (by unfold FoldInverse.row; rw [pairs_length]; unfold rad width at *; omega)] at out
  have l := left (front t) u (by simp at bit; omega)
  change project (front t) u = _ at out
  rw [out] at l
  apply l.trans
  unfold front
  have e := List.take_prefix (rad t) ((FoldInverse.row (state (t+1))).take (rad (t+1)))
  rwa [List.take_take,Nat.min_eq_left k] at e

end Inherit
open Inherit

theorem decimal_batch_inheritance (t a h : Nat)
    (ok : Probe.pass (a+h) (front t) (width (state t)) = true) :
    Probe.pass h (front (t+a)) (width (state (t+a))) = true := by
  induction a generalizing t with
  | zero => simpa using ok
  | succ a ih =>
    rw [Nat.succ_add, Probe.pass, Bool.and_eq_true] at ok
    have x := pass_more (front_step t) (front_bound _) (widths t).2 ok.2
    rw [show t+a.succ = t+1+a by omega]
    exact ih (t+1) x

end Continuum
