import Continuum.CarryRun
namespace Continuum
namespace RA

variable {p y : List Nat}

theorem Run.bound (r : Run p y 0) (i : Nat) (hi : i < p.length) : digit y i < 10 :=
  (r.valid i (by have := r.size; omega)).1

def Free (p : List Nat) := ∀ i < p.length, digit p i < 10
def Special (p : List Nat) := ∀ i < p.length, digit p i = 0 ∨ digit p i = 11
def Sym (p : List Nat) := ∀ i < p.length, digit p i = digit p (p.length - 1 - i)

theorem free_iff (r : Run p y 0) (sym : Sym p) :
    Free p ↔ y = y.reverse ∧ r.c p.length = 0 := by
  have hs := r.size
  have hz := r.init
  constructor
  · intro hf
    have zeros : ∀ i ≤ p.length, r.c i = 0 := by
      intro i
      induction i with
      | zero => exact fun _ => hz
      | succ i ih =>
        intro hi
        have := ih (by omega)
        have := hf i hi
        have := r.col i hi
        omega
    have he := zeros p.length (by omega)
    refine ⟨(symmetric_iff y).mpr ?_, he⟩
    rw [show y.length = p.length by omega]
    intro i hi
    have eq : ∀ j < p.length, digit y j = digit p j := by
      intro j hj
      have := r.col j hj
      have := zeros j (by omega)
      have := zeros (j+1) hj
      omega
    rw [eq i hi, eq _ (by omega), sym i hi]
  · rintro ⟨hy, he⟩
    have pal := (symmetric_iff y).mp hy
    rw [show y.length = p.length by omega] at pal
    have zeros : ∀ i ≤ p.length, r.c i = 0 ∧ r.c (p.length-i) = 0 := by
      intro i
      induction i with
      | zero => exact fun _ => ⟨hz, by simpa using he⟩
      | succ i ih =>
        intro hi
        obtain ⟨a,b⟩ := ih (by omega)
        have h := r.col i hi
        have g := r.col (p.length-1-i) (by omega)
        rw [show p.length-1-i+1 = p.length-i by omega, b, ← sym i hi, ← pal i hi] at g
        rw [show p.length-(i+1) = p.length-1-i by omega]
        have := r.bit (p.length-1-i)
        omega
    intro i hi
    have := (zeros (i+1) hi).1
    have := r.bound i hi
    have := r.col i hi
    omega

theorem overflow_necessity (r : Run p y 0) (sym : Sym p)
    (hy : y = y.reverse) (he : r.c p.length = 1) : Special p := by
  have hs := r.size
  have pal := (symmetric_iff y).mp hy
  rw [show y.length-1 = p.length by omega] at pal
  intro i
  induction i with
  | zero =>
    intro hi
    have a := r.col 0 hi
    have b := r.col (p.length-1-0) (by omega)
    rw [← sym 0 hi, show p.length-1-0+1 = p.length by omega, he] at b
    have d := pal 0 (by omega)
    rw [Nat.sub_zero, r.last, he] at d
    have := r.init
    have := r.bit (0+1)
    have := r.bit (p.length-1-0)
    omega
  | succ i ih =>
    intro hi
    have prev := ih (by omega)
    have a := r.col i (by omega)
    have b := r.col (i+1) hi
    have d := r.col (p.length-1-i) (by omega)
    have e := r.col (p.length-1-(i+1)) (by omega)
    rw [← sym i (by omega)] at d
    rw [← sym (i+1) hi, show p.length-1-(i+1)+1 = p.length-1-i by omega] at e
    have h := pal (i+1) (by omega)
    rw [show p.length-(i+1) = p.length-1-i by omega] at h
    have := r.bit i
    have := r.bit (i+1)
    have := r.bit (i+1+1)
    have := r.bit (p.length-1-i)
    have := r.bit (p.length-1-(i+1))
    have := r.bit (p.length-1-i+1)
    have := r.bound i (by omega)
    have := r.bound (i+1) hi
    have := r.bound (p.length-1-(i+1)) (by omega)
    have pe : digit p i = 11 * r.c (i+1) := by omega
    have pe' : digit p i = 11 * r.c (p.length-1-i+1) := by omega
    have eq : digit p (i+1) = r.c (p.length-1-i) + 10 * r.c (i+1+1) := by omega
    have eq' : r.c (p.length-1-i) = r.c (i+1+1) := by
      by_cases h0 : r.c (p.length-1-i) = 0 <;> omega
    omega

theorem special_pal (r : Run p y 0) (sym : Sym p) (good : Good p)
    (pos : 0 < p.length) (sp : Special p) : y = y.reverse := by
  have eq : ∀ i < p.length, digit p i = 11*r.c (i+1) ∧
      digit y i = r.c i + r.c (i+1) := by
    intro i hi
    have := sp i hi
    have := r.col i hi
    have := r.bound i hi
    have := r.bit i
    have := r.bit (i+1)
    omega
  have rev : ∀ i < p.length, r.c (i+1) = r.c (p.length-i) := by
    intro i hi
    have h := (eq (p.length-1-i) (by omega)).1
    rw [← sym i hi, show p.length-1-i+1 = p.length-i by omega] at h
    have := (eq i hi).1
    omega
  have hs := r.size
  have := (good (p.length-1) (by omega)).2 (by omega)
  have h := (eq (p.length-1) (by omega)).1
  rw [Nat.sub_add_cancel pos] at h
  have := r.bit p.length
  have hz := r.init
  have h0 := (eq 0 pos).2
  have h1 := rev 0 pos
  simp only [Nat.sub_zero, Nat.zero_add] at h1 h0
  have hl := r.last
  apply (symmetric_iff y).mpr
  rw [show y.length-1 = p.length by omega]
  intro i hi
  by_cases z : i = 0
  · subst i; simp only [Nat.sub_zero]; omega
  by_cases endi : i = p.length
  · subst i; rw [Nat.sub_self]; omega
  have a := (eq i (by omega)).2
  have b := (eq (p.length-i) (by omega)).2
  have := rev i (by omega)
  have j := rev (i-1) (by omega)
  rw [show i-1+1 = i by omega, show p.length-(i-1) = p.length-i+1 by omega] at j
  omega

end RA
open RA

theorem decimal_palindrome_criterion (n : Nat) (hn : 0 < n) :
    IsPalindrome 10 (reverseAdd n) ↔ Free (pairs (digits 10 n)) ∨ Special (pairs (digits 10 n)) := by
  obtain ⟨⟨r⟩, good, sym, pos⟩ := real_run n hn
  constructor
  · intro h
    by_cases e : r.c (pairs (digits 10 n)).length = 0
    · exact Or.inl ((free_iff r sym).mpr ⟨h,e⟩)
    · exact Or.inr (overflow_necessity r sym h (by have := r.bit (pairs (digits 10 n)).length; omega))
  · rintro (h|h)
    · exact ((free_iff r sym).mp h).1
    · exact special_pal r sym good pos h

end Continuum
