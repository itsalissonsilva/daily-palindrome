import Continuum.Rooted

namespace Continuum
open RA EnergySearch FoldInverse
namespace GrowthCode

-- Symbols -1,...,10 are stored with a shift of one.
def swapEdge (x : Nat) := if x = 0 then 11 else if x = 11 then 0 else x

variable {p y : List Nat} (r : Run p y 0)

def code : Nat → Nat
  | 0 => 1
  | i+1 => digit p i + 1 + r.c (i+1) - 10*r.c (p.length-i)

theorem cell (good : Good p) (sym : Sym p) (i : Nat) (hi : i < p.length) :
    code r (i+1) ≤ 11 ∧
    code r (p.length-i) = swapEdge (code r (i+1)) ∧
    code r (i+1) + r.c (p.length-1-i) =
      digit y (p.length-1-i) + 1 + r.c (i+1) ∧
    swapEdge (code r (i+1)) + r.c i =
      digit y i + 1 + r.c (p.length-i) := by
  have := (good i hi).1
  have lo := r.col i hi
  have hi' := r.col (p.length-1-i) (by omega)
  rw [← sym i hi, show p.length-1-i+1 = p.length-i by omega] at hi'
  have := r.bound i hi
  have := r.bound (p.length-1-i) (by omega)
  have := r.bit i
  have := r.bit (p.length-1-i)
  have := r.bit (i+1)
  have := r.bit (p.length-i)
  have e : code r (p.length-i) =
      digit p i + 1 + r.c (p.length-i) - 10*r.c (i+1) := by
    conv => lhs; arg 2; rw [show p.length-i = p.length-1-i+1 by omega]
    rw [code, ← sym i hi, show p.length-1-i+1 = p.length-i by omega,
      show p.length-(p.length-1-i) = i+1 by omega]
  rw [e,code]
  unfold swapEdge
  split <;> try split
  all_goals omega

theorem read (good : Good p) (sym : Sym p) (g : r.c p.length = 1) (i : Nat) (hi : i < p.length) :
    digit (pairs y) i + 2 = code r i + swapEdge (code r (i+1)) := by
  have size := r.size
  have h := (cell r good sym i hi).2.2.2
  rw [pair_at _ _ (by omega),show y.length-1 = p.length by omega]
  cases i with
  | zero =>
    rw [Nat.sub_zero] at *
    rw [r.last,code]
    have := r.init
    omega
  | succ j =>
    have e := (cell r good sym j (by omega)).2.2.1
    rw [show p.length-1-j = p.length-(j+1) by omega] at e
    omega

theorem regular (good : Good p) (sym : Sym p) (g : r.c p.length = 1) (f : Free (pairs y)) :
    ∀ i ≤ p.length, 1 ≤ code r i ∧ code r i ≤ 10 := by
  have size := r.size
  have small (i : Nat) (hi : i < p.length) : digit (pairs y) i < 10 :=
    f i (by rw [pairs_length]; omega)
  have high (i : Nat) (hi : i ≤ p.length) : code r i ≤ 10 := by
    generalize he : p.length-i = k
    induction k generalizing i with
    | zero =>
      rw [show i = p.length by omega]
      have pos : 0 < p.length := by
        have init := r.init
        apply Nat.pos_of_ne_zero
        intro h
        rw [show p.length = 0 by omega] at g
        omega
      have a := (cell r good sym 0 pos).2.1
      rw [Nat.sub_zero] at a
      have b := read r good sym g 0 pos
      rw [code] at b
      have := small 0 pos
      omega
    | succ k ih =>
      have h : i < p.length := by omega
      have ih := ih (i+1) (by omega) (by omega)
      have a := read r good sym g i h
      have := small i h
      unfold swapEdge at a
      split at a <;> try split at a
      all_goals omega
  intro i hi
  refine ⟨?_, high i hi⟩
  cases i with
  | zero => exact Nat.le_refl _
  | succ j =>
    have e := (cell r good sym j hi).2.1
    have := high (p.length-j) (by omega)
    unfold swapEdge at e
    split at e <;> omega

end GrowthCode
open GrowthCode

/-- A complete growth row is determined by a 12-symbol code with reflected
    endpoints. No carry-free assumption. The last pair repeats the first. -/
theorem decimal_growth_code (n : Nat) (hn : 0 < n) (g : width n < width (reverseAdd n)) :
    ∃ x : Nat → Nat, x 0 = 1 ∧ (∀ i ≤ width n, x i ≤ 11) ∧
      ∀ i < width n, x (width n-i) = swapEdge (x (i+1)) ∧
        digit (row (reverseAdd n)) i + 2 = x i + swapEdge (x (i+1)) := by
  obtain ⟨⟨r⟩,good,sym,_⟩ := real_run n hn
  unfold width at *
  rw [← pairs_length (digits 10 n)] at *
  have := r.size
  have := r.bit (pairs (digits 10 n)).length
  refine ⟨code r,rfl,?_,fun i hi => ⟨(cell r good sym i hi).2.1,read r good sym (by omega) i hi⟩⟩
  rintro (_|i) hi
  · exact show 1 ≤ 11 by decide
  · exact (cell r good sym i hi).1

/-- In a carry-free growth image the two exceptional symbols disappear.
    The mirror sums are consecutive sums with zero at both ends. -/
theorem decimal_free_growth (n : Nat) (hn : 0 < n) (g : width n < width (reverseAdd n))
    (free : Free (row (reverseAdd n))) :
    ∃ x : Nat → Nat, x 0 = 0 ∧ x (width n+1) = 0 ∧
      ∀ i ≤ width n, digit (row (reverseAdd n)) i = x i + x (i+1) := by
  obtain ⟨⟨r⟩,good,sym,pos⟩ := real_run n hn
  unfold width at *
  rw [← pairs_length (digits 10 n)] at *
  generalize hp : pairs (digits 10 n) = p at *
  have size := r.size
  have := r.bit p.length
  have hg : r.c p.length = 1 := by omega
  have h := regular r good sym hg free
  let x := fun i => if i ≤ p.length then code r i - 1 else 0
  have link (i : Nat) (hi : i < p.length) :
      digit (row (reverseAdd n)) i = x i + x (i+1) := by
    have a := read r good sym hg i hi
    have := h i (by omega)
    have := h (i+1) hi
    unfold row x
    unfold swapEdge at a
    simp only [ite_eq_left (show i ≤ p.length by omega), ite_eq_left (show i+1 ≤ p.length by omega)]
    split at a <;> try split at a
    all_goals omega
  have x0 : x 0 = 0 := by simp [x,code]
  have last : x (p.length+1) = 0 := by unfold x; rw [ite_eq_right (by omega)]
  refine ⟨x,x0,last,fun i hi => ?_⟩
  by_cases lt : i < p.length
  · exact link i lt
  rw [show i = p.length by omega,last,Nat.add_zero]
  have e := (cell r good sym 0 pos).2.1
  rw [Nat.sub_zero] at e
  have h1 := h 1 pos
  have eq : x p.length = x 1 := by
    unfold x
    change code r p.length = swapEdge (code r 1) at e
    rw [ite_eq_left (Nat.le_refl _),ite_eq_left (show 1 ≤ p.length from pos), e]
    unfold swapEdge
    rw [ite_eq_right (by omega),ite_eq_right (by omega)]
  have a := link 0 pos
  rw [x0,Nat.zero_add] at a
  rw [eq,← a]
  unfold row
  rw [pair_at _ _ (by omega),pair_at _ 0 (by omega),
    show (digits 10 (reverseAdd n)).length-1 = p.length by omega]
  simp [Nat.add_comm]

end Continuum
