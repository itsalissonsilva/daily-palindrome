import Continuum.WidthReturn

namespace Continuum
open RA EnergySearch FoldInverse WidthReturn
namespace Ordered

/-- Closed interval of pair sums, numbered from the units digit. -/
def Band (n l h v : Nat) : Prop :=
  h < width n ∧ ∀ i, l ≤ i → i ≤ h → digit (row n) i = v

/-- Two consecutive columns whose two output digits vanish synchronize
    all four adjacent carries. -/
theorem sync {p y : List Nat} (r : Run p y 0) (sym : Sym p)
    (i : Nat) (fit : i+1 < p.length)
    (l : digit y i = 0) (m : digit y (i+1) = 0)
    (u : digit y (p.length-1-i) = 0) (v : digit y (p.length-1-(i+1)) = 0) :
    digit p i = 9*r.c i ∧ r.c (i+1) = r.c i ∧
    digit p (i+1) = 9*r.c i ∧ r.c (i+2) = r.c i ∧
    r.c (p.length-i) = r.c i ∧ r.c (p.length-1-i) = r.c i := by
  have a := r.col i (by omega)
  have b := r.col (i+1) fit
  rw [show i+1+1=i+2 by omega] at b
  have c := r.col (p.length-1-i) (by omega)
  have d := r.col (p.length-1-(i+1)) (by omega)
  rw [← sym i (by omega),show p.length-1-i+1 = p.length-i by omega] at c
  rw [← sym (i+1) fit,show p.length-1-(i+1)+1 = p.length-1-i by omega] at d
  have := r.bit i
  have := r.bit (i+1)
  have := r.bit (p.length-1-i)
  have := r.bit (p.length-1-(i+1))
  have := r.bit (p.length-i)
  have := r.bit (i+2)
  rcases Nat.eq_zero_or_pos (r.c i) with e|e <;>
    rcases Nat.eq_zero_or_pos (r.c (i+1)) with f|f <;> omega

theorem widen {p y : List Nat} (r : Run p y 0) (sym : Sym p)
    (i : Nat) (fit : i+1 < p.length)
    (lo : ∀ j, i ≤ j → j ≤ i+1 → digit y j = 0)
    (hi : ∀ j, i ≤ j → j ≤ i+1 → digit y (p.length-1-j) = 0)
    (g : Nat) (bit : g ≤ 1) (margin : g ≤ i) (room : i+1+g < p.length)
    (left : g = 1 → digit y (p.length-i) = 0)
    (right : g = 1 → digit y (i+2) = 0) :
    (∀ j, i-g ≤ j → j ≤ i+1+g → digit p j = 9*r.c i) ∧ r.c (i+1) = r.c i := by
  obtain ⟨a,b,c,d,e,_⟩ := sync r sym i fit (lo i (by omega) (by omega))
    (lo (i+1) (by omega) (by omega)) (hi i (by omega) (by omega))
    (hi (i+1) (by omega) (by omega))
  refine ⟨?_,b⟩
  intro j hj jk
  by_cases k : j = i
  · rw [k,a]
  by_cases t : j = i+1
  · rw [t,c]
  have one : g = 1 := by omega
  by_cases s : j < i
  · have x := r.col (p.length-i) (by omega)
    rw [left one,← show p.length-1-j = p.length-i by omega,← sym j (by omega)] at x
    have z := r.col j (by omega)
    have := (r.valid j (by have := r.size; omega)).1
    have := r.bit j
    have := r.bit i
    have := r.bit (p.length-i+1)
    rw [show j+1 = i by omega] at z
    rw [show p.length-1-j = p.length-i by omega] at x
    rcases Nat.eq_zero_or_pos (r.c i) with w|w <;> omega
  · have x := r.col j (by omega)
    have z := r.col (p.length-1-j) (by omega)
    rw [← sym j (by omega),show p.length-1-j+1 = p.length-1-(i+1) by omega] at z
    have m := r.col (p.length-1-(i+1)) (by omega)
    rw [← sym (i+1) fit,hi (i+1) (by omega) (by omega),
      show p.length-1-(i+1)+1 = p.length-1-i by omega] at m
    have := (r.valid (p.length-1-j) (by have := r.size; omega)).1
    have := r.bit (p.length-1-j)
    have := r.bit i
    have := r.bit (p.length-1-i)
    have := r.bit (p.length-1-(i+1))
    have := r.bit (j+1)
    rw [show digit y j = 0 by rw [show j = i+2 by omega,right one],
      show r.c j = r.c i by rw [show j = i+2 by omega,d]] at x
    omega

theorem pullBand (n l h : Nat) (pos : 0 < n) (long : l+2 ≤ h)
    (zeros : Band (reverseAdd n) l h 0) :
    ∃ g b, width (reverseAdd n) = width n+g ∧ g ≤ 1 ∧ b ≤ 1 ∧ g < l ∧ b < l ∧
      Band n (l-g) h (9*b) := by
  obtain ⟨⟨r⟩,good,sym,ne⟩ := real_run n pos
  obtain ⟨sz,zero⟩ := zeros
  unfold width at sz ⊢
  unfold row at zero
  generalize ep : pairs (digits 10 n) = p at r good sym ne
  generalize ey : digits 10 (reverseAdd n) = y at r zero sz ⊢
  let g := r.c p.length
  have size : y.length = p.length + g := r.size
  have bit : g ≤ 1 := r.bit _
  have len : p.length = (digits 10 n).length := by rw [←ep,pairs_length]
  have inside (i : Nat) (lt : i < y.length) (u : digit (pairs y) i = 0) :
      0 < i ∧ i < p.length := by
    rw [pair_at _ _ lt] at u
    have last := (r.valid (y.length-1) (by omega)).2 (by omega)
    have a : 0 < i := by
      apply Classical.byContradiction
      intro z
      rw [show i = 0 by omega,Nat.sub_zero] at u
      omega
    refine ⟨a,?_⟩
    apply Classical.byContradiction
    intro z
    have := r.last
    rw [show i = p.length by omega] at u
    unfold g at *
    omega
  have lpos := (inside l (by omega) (zero l (by omega) (by omega))).1
  have hfit := (inside h (by omega) (zero h (by omega) (by omega))).2
  have lo (j : Nat) (a : l ≤ j) (b : j ≤ h) : digit y j = 0 := by
    have z := zero j a b
    rw [pair_at _ _ (by omega)] at z
    omega
  have hi (j : Nat) (a : l ≤ j+g) (b : j+g ≤ h) : digit y (p.length-1-j) = 0 := by
    have z := zero (j+g) a b
    rw [pair_at _ _ (by omega),show y.length-1-(j+g) = p.length-1-j by omega] at z
    omega
  have block (i : Nat) (li : l ≤ i) (ih : i+1+g ≤ h) :
      (∀ j, i-g ≤ j → j ≤ i+1+g → digit p j = 9*r.c i) ∧ r.c (i+1) = r.c i := by
    apply widen r sym i (by omega) (fun j a b => lo j (by omega) (by omega))
      (fun j a b => hi j (by omega) (by omega)) g bit (by omega) (by omega)
    · intro e
      rw [← show p.length-1-(i-1) = p.length-i by omega]
      exact hi _ (by omega) (by omega)
    · intro e
      exact lo _ (by omega) (by omega)
  have same (j : Nat) (a : l ≤ j) (b : j+g ≤ h) : r.c j = r.c l := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases e : j+1 = l
      · rw [e]
      exact (block j (by omega) b).2.trans (ih (by omega) (by omega))
  have margin : g < l := by
    apply Classical.byContradiction
    intro z
    have f := (block l (by omega) (by omega)).1 0 (by omega) (by omega)
    have c := r.col 0 ne
    rw [r.init,Nat.add_zero,show 0+1 = 1 by rfl] at c
    have := r.init
    have := r.bit l
    have := (r.valid 0 (by omega)).1
    have hs := sym 0 ne
    have := (good (p.length-1) (by omega)).2 (by omega)
    rw [Nat.sub_zero] at hs
    rw [show l = 1 by omega] at f
    have := r.bit 1
    rcases Nat.eq_zero_or_pos (r.c 1) with w|w <;> omega
  have first : r.c l < l := by
    have := r.bit l
    by_cases e : l = 1
    · subst l
      have a := r.col 0 ne
      have b := r.col (p.length-1) (by omega)
      have h0 := sym 0 ne
      rw [Nat.sub_zero] at h0
      rw [r.init,Nat.add_zero,show 0+1 = 1 by rfl] at a
      rw [show p.length-1+1 = p.length by omega] at b
      have := (r.valid (p.length-1) (by omega)).1
      unfold g at margin
      omega
    omega
  refine ⟨g,r.c l,by omega,bit,r.bit _,margin,first,?_⟩
  refine ⟨by unfold width; omega,?_⟩
  intro j a b
  let i := min (max l j) (h-1-g)
  have aa : l ≤ i := by unfold i; omega
  have bb : i+1+g ≤ h := by unfold i; omega
  unfold row
  rw [ep,(block i aa bb).1 j (by unfold i; omega) (by unfold i; omega),
    same i aa (by omega)]

/-- Descending through a real orbit, stop at the first all-nine band.
    If none occurs, the initial row must already cover the expanded band. -/
theorem trace (n t l h : Nat) (pos : 0 < n) (long : l+2 ≤ h)
    (zeros : Band (decimalOrbit n t) l h 0) :
    ∃ s g, s ≤ t ∧ width (decimalOrbit n t) = width (decimalOrbit n s)+g ∧
      g < l ∧ ((s = 0 ∧ Band n (l-g) h 0) ∨
      (s < t ∧ 1 < l ∧ Band (decimalOrbit n s) (l-g) h 9)) := by
  induction t generalizing l with
  | zero =>
    rw [decimalOrbit] at zeros
    have lp : 0 < l := by
      obtain ⟨_,good,sym,nonempty⟩ := real_run n pos
      have a := sym 0 nonempty
      rw [Nat.sub_zero] at a
      have := (good _ (show (pairs (digits 10 n)).length-1 < (pairs (digits 10 n)).length by omega)).2
        (by omega)
      have b := zeros.2 l (by omega) (by omega)
      unfold row at b
      apply Classical.byContradiction
      intro bad
      rw [show l = 0 by omega] at b
      omega
    exact ⟨0,0,by omega,rfl,lp,.inl ⟨rfl,zeros⟩⟩
  | succ t ih =>
    obtain ⟨g,b,sz,bit,bbit,margin,first,p⟩ := pullBand _ _ _ (span n t pos).1 long zeros
    rw [decimalOrbit]
    by_cases e : b = 0
    · rw [e,Nat.mul_zero] at p
      obtain ⟨s,f,le,eq,lt,hp⟩ := ih (l-g) (by omega) p
      refine ⟨s,g+f,by omega,by omega,by omega,?_⟩
      rw [← Nat.sub_sub]
      rcases hp with a|⟨a,c,b⟩
      · exact .inl a
      · exact .inr ⟨by omega,by omega,b⟩
    · rw [show b = 1 by omega,Nat.mul_one] at p
      exact ⟨t,g,by omega,sz,margin,.inr ⟨by omega,by omega,p⟩⟩

end Ordered
open Ordered

theorem decimal_ordered_ancestry (t l h : Nat) (long : l+2 ≤ h)
    (zeros : Band (decimalOrbit 196 t) l h 0) :
    ∃ s g, s < t ∧ width (decimalOrbit 196 t) = width (decimalOrbit 196 s)+g ∧
      g < l ∧ 1 < l ∧ t ≤ s+4*g+4 ∧ Band (decimalOrbit 196 s) (l-g) h 9 := by
  obtain ⟨s,g,le,eq,lt,hp⟩ := trace _ _ _ _ (by decide) long zeros
  rcases hp with ⟨_,a⟩|⟨a,c,b⟩
  · have := a.1
    have : width 196 = 3 := by decide +kernel
    omega
  have e := (span _ (t-s) (span 196 s (by decide)).1).2.2
  rw [join,show s+(t-s) = t by omega] at e
  have := (bounds (outer (decimalOrbit 196 t))).2
  exact ⟨s,g,a,eq,lt,c,by omega,b⟩

theorem decimal_196_exterior (t : Nat) :
    ¬ Band (decimalOrbit 196 t) 1 3 0 := by
  intro z
  obtain ⟨_,_,_,_,_,lt,_⟩ := decimal_ordered_ancestry t 1 3 (by decide) z
  omega

end Continuum
#print axioms Continuum.decimal_196_exterior

#print axioms Continuum.decimal_ordered_ancestry
