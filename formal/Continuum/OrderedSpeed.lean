import Continuum.WidthReturn

namespace Continuum
open RA EnergySearch FoldInverse WidthReturn
namespace OrderedSpeed

def second (n : Nat) := digit (row n) 1

def Tight (n : Nat) :=
  2*width (reverseAdd n)+fast (outer n) = 2*width n+1+fast (outer (reverseAdd n))

theorem rules (n : Nat) (pos : 0 < n) (wide : 2 ≤ width n) (t : Tight n) :
    let x := reverseAdd n
    (outer x = 1 → outer n = 10) ∧
    (outer x = 10 → outer n = 9) ∧
    (outer x = 9 → outer n = 18 ∧ 8 ≤ second x ∧ (16 ≤ second n → 10 ≤ second x)) ∧
    (outer x = 18 → outer n = 9 ∧ second n ≤ 9 ∧ (8 ≤ second n → 16 ≤ second x)) := by
  obtain ⟨⟨r⟩,good,sym,ne⟩ := real_run n pos
  have h : (row n).length = width n := pairs_length _
  change Run (row n) (digits 10 (reverseAdd n)) 0 at r
  change Good (row n) at good
  change Sym (row n) at sym
  let p := row n
  let y := digits 10 (reverseAdd n)
  have l : p.length = width n := h
  have sz : y.length = p.length+r.c p.length := r.size
  have a := r.col 0 (by omega)
  have b := r.col 1 (by omega)
  have c := r.col (p.length-1) (by omega)
  have d := r.col (p.length-1-1) (by omega)
  rw [r.init] at a
  rw [← show (row n).length-1-0 = p.length-1 by rw [Nat.sub_zero],
    ← sym 0 (by omega),show (row n).length-1-0+1 = p.length by omega] at c
  rw [← sym 1 (by omega),show p.length-1-1+1 = p.length-1 by omega] at d
  have v0 := r.bound 0 (by omega)
  have v1 := r.bound 1 (by omega)
  have v2 := r.bound (p.length-1) (by omega)
  have v3 := r.bound (p.length-1-1) (by omega)
  have outerPos : 0 < digit (row n) 0 := by
    rw [sym 0 (by omega)]
    exact (good _ (by omega)).2 (by omega)
  have := (good 0 (by omega)).1
  have := (good 1 (by omega)).1
  have := r.bit p.length
  have := r.bit 1
  have := r.bit 2
  have := r.bit (p.length-1)
  have := r.bit (p.length-1-1)
  have endbit := r.last
  change 2*y.length + fast (digit (row n) 0) =
    2*width n+1+fast (digit (pairs y) 0) at t
  change (digit (pairs y) 0 = 1 → digit (row n) 0 = 10) ∧
    (digit (pairs y) 0 = 10 → digit (row n) 0 = 9) ∧
    (digit (pairs y) 0 = 9 → digit (row n) 0 = 18 ∧ 8 ≤ digit (pairs y) 1 ∧
      (16 ≤ digit (row n) 1 → 10 ≤ digit (pairs y) 1)) ∧
    (digit (pairs y) 0 = 18 → digit (row n) 0 = 9 ∧ digit (row n) 1 ≤ 9 ∧
      (8 ≤ digit (row n) 1 → 16 ≤ digit (pairs y) 1))
  rw [pair_at y 0 (by omega),Nat.sub_zero] at t ⊢
  rw [pair_at y 1 (by omega)]
  unfold p y at *
  simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,show 1+1=2 by rfl] at *
  by_cases g : r.c (row n).length = 0
  · rw [show (digits 10 (reverseAdd n)).length = (row n).length by omega] at t ⊢
    constructor
    · omega
    constructor
    · intro e
      rw [e] at t
      unfold fast at t
      repeat' first | split at t | omega
    constructor
    · intro e
      rw [e] at t
      unfold fast at t
      repeat' first | split at t | omega
    · omega
  · rw [show (digits 10 (reverseAdd n)).length-1 = (row n).length by omega] at t ⊢
    omega

theorem tightEnd (n t : Nat) (pos : 0 < n)
    (eq : 2*width (decimalOrbit n (t+1))+fast (outer n) =
      2*width n+(t+1)+fast (outer (decimalOrbit n (t+1)))) :
    Tight (decimalOrbit n t) ∧
    2*width (decimalOrbit n t)+fast (outer n) =
      2*width n+t+fast (outer (decimalOrbit n t)) := by
  have h := (span n t pos).2.1
  have s := (step_age _ (span n t pos).1).1
  rw [decimalOrbit] at eq
  unfold Tight
  omega

theorem noSeven (n : Nat) (pos : 0 < n) (wide : 2 ≤ width n)
    (eq : 2*width (decimalOrbit n 7)+fast (outer n) =
      2*width n+7+fast (outer (decimalOrbit n 7))) (f : outer (decimalOrbit n 7) = 1) :
    False := by
  have step (i : Nat) (s : Tight (decimalOrbit n i)) :=
    rules _ (span n i pos).1 (Nat.le_trans wide (Layered.path n i pos).1) s
  obtain ⟨s6,e6⟩ := tightEnd n 6 pos eq
  obtain ⟨s5,e5⟩ := tightEnd n 5 pos e6
  obtain ⟨s4,e4⟩ := tightEnd n 4 pos e5
  obtain ⟨s3,e3⟩ := tightEnd n 3 pos e4
  obtain ⟨s2,e2⟩ := tightEnd n 2 pos e3
  obtain ⟨s1,e1⟩ := tightEnd n 1 pos e2
  obtain ⟨s0,e0⟩ := tightEnd n 0 pos e1
  have a := (step 6 s6).1 f
  have b := (step 5 s5).2.1 a
  obtain ⟨c,_,_⟩ := (step 4 s4).2.2.1 b
  obtain ⟨d,small,_⟩ := (step 3 s3).2.2.2 c
  obtain ⟨e,_,edge⟩ := (step 2 s2).2.2.1 d
  obtain ⟨u,_,large⟩ := (step 1 s1).2.2.2 e
  have clash : 10 ≤ second (decimalOrbit n 3) :=
    edge (large ((step 0 s0).2.2.1 u).2.1)
  omega

end OrderedSpeed
open OrderedSpeed

theorem decimal_ordered_speed (n d : Nat) (pos : 0 < n) (wide : 2 ≤ width n)
    (long : 7 ≤ d) :
    2*width (decimalOrbit n d) ≤ 2*width n + d + 2 := by
  apply Classical.byContradiction
  intro bad
  let m := decimalOrbit n (d-7)
  have p : 0 < m := (span n (d-7) pos).1
  have s := (span n (d-7) pos).2.1
  have w : 2 ≤ width m := Nat.le_trans wide (Layered.path _ _ pos).1
  change 2*width m+fast (outer n) ≤ 2*width n+(d-7)+fast (outer m) at s
  have r := (span m 7 p).2.1
  have a := (bounds (outer (decimalOrbit m 7))).1
  have e : decimalOrbit n d = decimalOrbit m 7 := by
    unfold m
    rw [join,show d-7+7=d by omega]
  rw [e] at bad
  have hi : fast (outer (decimalOrbit m 7)) = 3 := by omega
  have last := (span m 7 p).1
  obtain ⟨_,good,sym,ne⟩ := real_run _ last
  have u := sym 0 ne
  rw [Nat.sub_zero] at u
  have z := (good _ (show (pairs (digits 10 (decimalOrbit m 7))).length-1 <
      (pairs (digits 10 (decimalOrbit m 7))).length by omega)).2 (by omega)
  apply noSeven _ p w (by omega)
  unfold fast outer at hi
  unfold outer
  repeat' first | split at hi | omega

end Continuum
#print axioms Continuum.decimal_ordered_speed
