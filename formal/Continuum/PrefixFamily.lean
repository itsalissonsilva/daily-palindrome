import Continuum.Criterion
namespace Continuum
open RA

/-- Digits numbered from the left, starting at zero. -/
def front (l : List Nat) (i : Nat) := digit l (l.length-1-i)

def BadPrefix (l : List Nat) : Prop :=
  4 ≤ l.length ∧ front l 0 = 1 ∧ front l 1 = 1 ∧ front l 2 > front l 3 + 1

private theorem algebra
    (p q a b c d e g h i j w : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) (hd : d ≤ 1) (he : e ≤ 1)
    (hh : h < 10) (hi : i < 10)
    (hj : j < 10)
    (l1 : p+1 = g+10*a) (r1 : p+c = h+10*b)
    (l2 : q+a = i+10*d) (r2 : q+e = j+10*c)
    (h1 : g+b = 1) (h2 : i+h < 10) (h3 : j ≤ w) :
    i+h ≤ w+1 := by
  have hpc : (p = 0 ∧ a = 0 ∧ b = 0 ∧ h = c) ∨
      (p = 9 ∧ a = 1 ∧ b = 1 ∧ h = 0 ∧ c = 1) := by
    rcases (show b = 0 ∨ b = 1 by omega) with hb | hb <;>
      rcases (show a = 0 ∨ a = 1 by omega) with ha | ha <;> omega
  rcases hpc with ⟨_,_,_,_⟩ | ⟨_,_,_,_,_⟩ <;>
    rcases (show c = 0 ∨ c = 1 by omega) with hc | hc <;>
    rcases (show d = 0 ∨ d = 1 by omega) with hd | hd <;> omega

private theorem previous {p y : List Nat} (r : Run p y 0)
    (sym : Sym p) (good : Good p) (len : 4 ≤ y.length)
    (h0 : digit (pairs y) 0 = 1) (h1 : digit (pairs y) 1 = 1)
    (h2 : digit (pairs y) 2 < 10) :
    digit (pairs y) 2 ≤ digit (pairs y) 3 + 1 := by
  have hs := r.size
  have hb := r.bit p.length
  have hp : 3 ≤ p.length := by omega
  have bound := (good (p.length-1) (by omega)).2 (by omega)
  have eq0 := sym 0 (by omega)
  rw [Nat.sub_zero] at eq0
  have low0 := r.col 0 (by omega)
  rw [r.init, Nat.zero_add] at low0
  have high0 := r.col (p.length-1) (by omega)
  rw [← eq0, show p.length-1+1 = p.length by omega] at high0
  have hy0 := (r.valid (y.length-1) (by omega)).2 (by omega)
  rw [pair_at y 0 (by omega), Nat.sub_zero] at h0
  have hb1 := r.bit 1
  have hy := r.bound (p.length-1) (by omega)
  have out : digit p 0 = 10 ∧ r.c 1 = 1 ∧ r.c p.length = 1 := by omega
  have he : y.length-1 = p.length := by omega
  rw [pair_at y 1 (by omega), he] at h1
  rw [pair_at y 2 (by omega), he] at h2
  rw [pair_at y 2 (by omega), pair_at y 3 (by omega), he]
  have he1 : digit y (p.length-1) = r.c (p.length-1) := by omega
  rw [he1] at h1
  have lo1 := r.col 1 (by omega)
  rw [out.2.1] at lo1
  have lo2 := r.col 2 (by omega)
  have hi1 := r.col (p.length-1-1) (by omega)
  have hi2 := r.col (p.length-1-2) (by omega)
  rw [← sym 1 (by omega), show p.length-1-1+1 = p.length-1 by omega,
      show p.length-1-1 = p.length-2 by omega] at hi1
  rw [← sym 2 (by omega), show p.length-1-2+1 = p.length-2 by omega,
      show p.length-1-2 = p.length-3 by omega] at hi2
  exact algebra (digit p 1) (digit p 2) (r.c 2) (r.c (p.length-1)) (r.c (p.length-2))
    (r.c 3) (r.c (p.length-3)) (digit y 1) (digit y (p.length-2)) (digit y 2)
    (digit y (p.length-3)) (digit y 3 + digit y (p.length-3)) (r.bit _) (r.bit _) (r.bit _) (r.bit _) (r.bit _)
    (r.bound _ (by omega))
    (r.bound 2 (by omega)) (r.bound _ (by omega))
    lo1 hi1 lo2 hi2 h1 h2 (by omega)

theorem double_step_prefix (x : Nat) (hx : 0 < x)
    (pal : IsPalindrome 10 (reverseAdd (reverseAdd x))) :
    ¬ BadPrefix (digits 10 (reverseAdd (reverseAdd x))) := by
  let n := reverseAdd x
  let p := pairs (digits 10 n)
  let y := digits 10 (reverseAdd n)
  have hn : 0 < n := by unfold n reverseAdd; omega
  obtain ⟨⟨r⟩, good, sym, pos⟩ := real_run n hn
  change Run p y 0 at r
  change y = y.reverse at pal
  change ¬ BadPrefix y
  rintro ⟨len,h0,h1,h2⟩
  have a := (symmetric_iff y).mp pal 0 (by omega)
  have b := (symmetric_iff y).mp pal 1 (by omega)
  have c := (symmetric_iff y).mp pal 2 (by omega)
  have d := (symmetric_iff y).mp pal 3 (by omega)
  unfold front at h0 h1 h2
  have hs := r.size
  have hb := r.bit p.length
  have ze := r.init
  have free : r.c p.length = 0 := by
    by_cases e : r.c p.length = 0
    · exact e
    have ov : r.c p.length = 1 := by omega
    have sp : Special p := overflow_necessity r sym pal ov
    have s0 := sp 0 (by omega)
    have s1 := sp 1 (by omega)
    have s2 := sp 2 (by omega)
    have l0 := r.col 0 (by omega)
    rw [Nat.zero_add] at l0
    have l1 := r.col 1 (by omega)
    have l2 := r.col 2 (by omega)
    rw [show 1+1 = 2 by rfl] at l1
    rw [show 2+1 = 3 by rfl] at l2
    have := r.bit 1
    have := r.bit 2
    have := r.bit 3
    have := r.bound 2 (by omega)
    omega
  have hf : Free p := (free_iff r sym).mpr ⟨pal, free⟩
  have hz : ∀ i ≤ p.length, r.c i = 0 := by
    intro i
    induction i with
    | zero => exact fun _ => ze
    | succ i ih =>
      intro hi
      have := ih (by omega)
      have := hf i hi
      have := r.col i hi
      omega
  have eq : ∀ i < p.length, digit p i = digit y i := by
    intro i hi
    have := r.col i hi
    have := hz i (by omega)
    have := hz (i+1) hi
    omega
  obtain ⟨⟨prev⟩, g, s, _⟩ := real_run x hx
  have len' : 4 ≤ (digits 10 (reverseAdd x)).length := by
    change 4 ≤ (digits 10 n).length
    rw [← pairs_length]
    change 4 ≤ p.length
    omega
  have h := previous prev s g len' ((eq 0 (by omega)).trans (a.trans h0))
    ((eq 1 (by omega)).trans (b.trans h1)) (hf 2 (by omega))
  change digit p 2 ≤ digit p 3 + 1 at h
  rw [eq 2 (by omega), eq 3 (by omega)] at h
  omega

theorem orbit196_prefix_exclusion (t : Nat) (pal : IsPalindrome 10 (decimalOrbit 196 t)) :
    ¬ BadPrefix (digits 10 (decimalOrbit 196 t)) := by
  have pos : ∀ j, 0 < decimalOrbit 196 j := by
    intro j
    induction j with
    | zero => decide
    | succ j ih => rw [decimalOrbit, reverseAdd]; omega
  match t with
  | 0 => exact False.elim ((by unfold IsPalindrome; decide : ¬ IsPalindrome 10 (decimalOrbit 196 0)) pal)
  | 1 => exact False.elim ((by unfold IsPalindrome; decide : ¬ IsPalindrome 10 (decimalOrbit 196 1)) pal)
  | j+2 => exact double_step_prefix _ (pos j) pal

end Continuum
