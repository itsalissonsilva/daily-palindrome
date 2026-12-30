import Continuum.EnergySplice

namespace Continuum
open RA
namespace FoldInverse

/-- Low carry out and high carry in. -/
def bits : List (Nat × Nat) := [(0,0),(0,1),(1,0),(1,1)]

def inner (p : List Nat) (i k : Nat) :=
  (List.range k).map fun j => digit p (i+j)

private theorem peel (p : List Nat) (i k : Nat) :
    inner p i (k+2) = digit p i :: (inner p (i+1) k ++ [digit p (i+k+1)]) := by
  apply List.ext_getElem
  · simp [inner]
  intro j hj hj'
  simp only [inner, List.length_map, List.length_range] at hj
  cases j with
  | zero => simp [inner]
  | succ j =>
    simp only [inner, List.getElem_map, List.getElem_range, List.getElem_cons_succ]
    by_cases h : j < k
    · rw [List.getElem_append_left (by simpa using h)]
      simp only [List.getElem_map, List.getElem_range]
      congr 1; omega
    · have he : j = k := by omega
      subst j
      rw [List.getElem_append_right (by simp)]
      simp [Nat.add_assoc]

/-- Share suffix computations with the same pending digit in kernel reduction. -/
def pending (x : Nat) (next : Nat → List (List Nat)) :=
  if x = 0 then next 0 else
  if x = 1 then next 1 else
  if x = 2 then next 2 else
  if x = 3 then next 3 else
  if x = 4 then next 4 else
  if x = 5 then next 5 else
  if x = 6 then next 6 else
  if x = 7 then next 7 else
  if x = 8 then next 8 else
  if x = 9 then next 9 else
  next x

private theorem pending_eq (x : Nat) (next : Nat → List (List Nat)) :
    pending x next = next x := by
  unfold pending
  repeat' first | split | subst x; rfl | rfl

/-- Read the same output row from both ends, returning entire input rows.
    The base case checks the extra output column for even input with growth. -/
def back (z : List Nat) (g : Nat) : Nat → Nat → Nat → Nat → Nat → List (List Nat)
  | 0, i, a, b, c =>
    if a = b ∧ (g = 0 ∨ digit z i = c+c) then [[]] else []
  | k+1, i, a, b, c =>
    bits.flatMap fun (f,e) =>
      let v := digit z i
      let q := if g = 0 then (v+10*(f+b)-a-e)/2 else v+10*f-a-c
      let l := (q+a)%10
      let h := (q+e)%10
      if q ≤ 18 ∧ (i = 0 → 0 < q) ∧ (q+a)/10 = f ∧ (q+e)/10 = b ∧
          v = l+(if g = 0 then h else c) then
        match k with
        | 0 => if f = b ∧ e = a ∧ q%2 = 0 then [[q]] else []
        | j+1 => (pending (if g = 0 then 0 else h) (fun u => back z g j (i+1) f e u)).map
            fun t => q :: (t ++ [q])
      else []

def parents (z : List Nat) :=
  back z 0 z.length 0 0 0 0 ++ back z 1 (z.length-1) 0 0 1 1

def forest : Nat → List Nat → List (List Nat)
  | 0, z => [z]
  | d+1, z => (parents z).flatMap (forest d)

def row (n : Nat) := pairs (digits 10 n)

def long : Nat := 1012162441407446053213140909072930257677066285672601406317350703216166592570676862028280909141302351644694244161219
private theorem back_step (z : List Nat) (g k i a b c : Nat) :
    back z g (k+1) i a b c =
    bits.flatMap fun (f,e) =>
      let v := digit z i
      let q := if g = 0 then (v+10*(f+b)-a-e)/2 else v+10*f-a-c
      let l := (q+a)%10
      let h := (q+e)%10
      if q ≤ 18 ∧ (i = 0 → 0 < q) ∧ (q+a)/10 = f ∧ (q+e)/10 = b ∧
          v = l+(if g = 0 then h else c) then
        match k with
        | 0 => if f = b ∧ e = a ∧ q%2 = 0 then [[q]] else []
        | j+1 => (pending (if g = 0 then 0 else h) (fun u => back z g j (i+1) f e u)).map
            fun t => q :: (t ++ [q])
      else [] := by cases k <;> rfl

private theorem back_zero (z : List Nat) (g i a b c : Nat) :
    back z g 0 i a b c = if a = b ∧ (g = 0 ∨ digit z i = c+c) then [[]] else [] := by rfl

private theorem scan_real {p y : List Nat} (r : Run p y 0) (good : Good p)
    (sym : ∀ i < p.length, digit p i = digit p (p.length-1-i))
    (even : ∀ i, i+i+1 = p.length → digit p i % 2 = 0)
    (k i : Nat) (size : i+i+k = p.length) :
    inner p i k ∈ back (pairs y) (r.c p.length) k i (r.c i) (r.c (p.length-i))
      (if r.c p.length = 0 then 0 else digit y (p.length-i)) := by
  induction k using Nat.strongRecOn generalizing i with
  | ind k ih =>
    have ys := r.size
    have bit := r.bit p.length
    cases k with
    | zero =>
      rw [back_zero]
      have eq : p.length-i = i := by omega
      rw [eq, ite_eq_left]
      · simp [inner]
      refine ⟨rfl, ?_⟩
      by_cases h : r.c p.length = 0
      · exact Or.inl h
      right
      rw [ite_eq_right h, pair_at y i (by omega), show y.length-1-i = i by omega]
    | succ k =>
      have hi : i < p.length := by omega
      have s := sym i hi
      have l := r.col i hi
      have h := r.col (p.length-1-i) (by omega)
      rw [← s, show p.length-1-i+1 = p.length-i by omega] at h
      have lb := (r.valid i (by omega)).1
      have hb := (r.valid (p.length-1-i) (by omega)).1
      have v := pair_at y i (by omega)
      have gu : digit (pairs y) i = digit y i + (if r.c p.length = 0 then
          digit y (p.length-1-i) else digit y (p.length-i)) := by
        rw [v]
        split <;> congr 2 <;> omega
      have eq : (if r.c p.length = 0 then
          (digit (pairs y) i + 10*(r.c (i+1)+r.c (p.length-i))-r.c i-r.c (p.length-1-i))/2
          else digit (pairs y) i + 10*r.c (i+1)-r.c i-
            (if r.c p.length = 0 then 0 else digit y (p.length-i))) = digit p i := by
        by_cases hg : r.c p.length = 0 <;> simp [hg] at gu ⊢ <;> omega
      rw [back_step]
      apply List.mem_flatMap.mpr
      refine ⟨(r.c (i+1), r.c (p.length-1-i)), ?_, ?_⟩
      · have := r.bit (i+1)
        have := r.bit (p.length-1-i)
        simp [bits]; omega
      dsimp only
      rw [eq, show (digit p i + r.c i)%10 = digit y i by omega,
          show (digit p i + r.c (p.length-1-i))%10 = digit y (p.length-1-i) by omega,
          ite_eq_left]
      · cases k with
        | zero =>
          dsimp only
          rw [ite_eq_left (by refine ⟨?_,?_,even i size⟩ <;> congr 1 <;> omega)]
          simp [inner, List.range_succ]
        | succ j =>
          dsimp only
          rw [pending_eq]
          apply List.mem_map.mpr
          refine ⟨inner p (i+1) j, ?_, ?_⟩
          · rw [show p.length-1-i = p.length-(i+1) by omega]
            exact ih j (by omega) (i+1) (by omega)
          · rw [peel, show i+j+1 = p.length-1-i by omega, ← s]
      · refine ⟨(good i hi).1, ?_, by omega, by omega, ?_⟩
        · intro he
          rw [s]
          exact (good _ (by omega)).2 (by omega)
        · by_cases hg : r.c p.length = 0 <;> simp [hg] at gu ⊢ <;> omega

theorem parent_real (n : Nat) (hn : 0 < n) :
    row n ∈ parents (row (reverseAdd n)) := by
  obtain ⟨⟨r⟩, good, sym, _⟩ := real_run _ hn
  have even : ∀ i, i+i+1 = (pairs (digits 10 n)).length →
      digit (pairs (digits 10 n)) i % 2 = 0 := by
    intro i hi
    rw [pairs_length] at hi
    rw [pair_at _ i (by omega), show (digits 10 n).length-1-i = i by omega]
    omega
  generalize hp : pairs (digits 10 n) = p at *
  generalize hy : digits 10 (reverseAdd n) = y at *
  have h := scan_real r good sym even p.length 0 (by omega)
  have all : inner p 0 p.length = p := by
    apply List.ext_getElem
    · simp [inner]
    intro i hi hi'
    simp [inner, get p i hi']
  rw [all, Nat.sub_zero, r.last, r.init] at h
  have ys := r.size
  have bit := r.bit p.length
  unfold row
  unfold parents
  rw [hp, hy, pairs_length, List.mem_append]
  by_cases hg : r.c p.length = 0
  · left
    rw [show y.length = p.length by omega]
    simpa [hg] using h
  · right
    rw [show y.length-1 = p.length by omega]
    simpa [show r.c p.length = 1 by omega] using h

theorem path_real (n d : Nat) (hn : 0 < n) :
    row n ∈ forest d (row (decimalOrbit n d)) := by
  induction d with
  | zero => simp [forest,decimalOrbit]
  | succ d ih =>
    have pos : ∀ t, 0 < decimalOrbit n t := by
      intro t
      induction t with
      | zero => exact hn
      | succ t ih' => rw [decimalOrbit, reverseAdd]; omega
    exact List.mem_flatMap.mpr ⟨_, parent_real _ (pos d), ih⟩

end FoldInverse
end Continuum
