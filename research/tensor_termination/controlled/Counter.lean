import Std

namespace Controlled

def T (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else (3*n+1)/2

theorem te (t : Nat) : T (2*t) = t := by
  unfold T
  split <;> omega

theorem to_eq (t : Nat) : T (2*t+1) = 3*t+2 := by
  unfold T
  split <;> omega

inductive Cross : Nat → Nat → Nat → Prop where
  | last (t c : Nat) (small : c < 3) : Cross (2*t) c t
  | even {t c y} : Cross t c y → Cross (2*t) (c+3) y
  | odd {t c y} : Cross (3*t+2) (c+2) y → Cross (2*t+1) c y

inductive Hits : Nat → Prop where
  | one : Hits 1
  | prev (x : Nat) : Hits (T x) → Hits x

theorem odd_bound (t : Nat) (h : 3 ≤ t) : (3*t+2)^3 ≤ 4*(2*t+1)^3 := by
  obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le h
  have h2 := Nat.zero_le (z*z)
  have h3 := Nat.zero_le (z*z*z)
  simp only [Nat.pow_succ, Nat.pow_zero]
  grind

theorem cube_mono {x y : Nat} (h : x ≤ y) : x^3 ≤ y^3 :=
  Nat.pow_le_pow_left h _

theorem power_pos (c : Nat) : 1 ≤ 2^c := Nat.two_pow_pos c

theorem bound {x c y} (p : Cross x c y) :
    y ≤ 8 ∨ 2 * 2^c * y^3 ≤ x^3 := by
  induction p with
  | last t c small =>
    right
    have a : 2^c ≤ 4 := Nat.pow_le_pow_right (by decide : 0 < 2) (show c ≤ 2 by omega)
    rw [Nat.mul_pow]
    exact Nat.mul_le_mul_right _ (by omega)
  | @even t c y _ ih =>
    rcases ih with h | h
    · exact Or.inl h
    right
    rw [Nat.pow_add, Nat.mul_pow]
    have m := Nat.mul_le_mul_left (2^3) h
    grind
  | @odd t c y _ ih =>
    rcases ih with h | h
    · exact Or.inl h
    by_cases ht : 3 ≤ t
    · right
      have b := Nat.le_trans h (odd_bound t ht)
      rw [Nat.pow_add] at b
      grind
    left
    have s : 3*t+2 ≤ 8 := by omega
    have d : 1 ≤ 2 * 2^(c+2) := by have := power_pos (c+2); omega
    have l := Nat.mul_le_mul_right (y^3) d
    have r := cube_mono s
    apply Classical.byContradiction
    intro hy
    have u := cube_mono (show 9 ≤ y by omega)
    omega

theorem drop {x y} (hx : 8 < x) (p : Cross x 0 y) : y < x := by
  rcases bound p with h | h
  · omega
  apply Classical.byContradiction
  intro hxy
  have a := cube_mono (show x ≤ y by omega)
  have b := cube_mono (show 1 ≤ x by omega)
  simp at h
  omega

theorem trace {x c y} (p : Cross x c y) (finish : Hits y) : Hits x := by
  induction p with
  | last t c _ => exact Hits.prev _ (by rw [te]; exact finish)
  | even _ ih => exact Hits.prev _ (by rw [te]; exact ih finish)
  | odd _ ih => exact Hits.prev _ (by rw [to_eq]; exact ih finish)

theorem positive {x c y} (p : Cross x c y) (h : 0 < x) : 0 < y := by
  induction p with
  | last => omega
  | even _ ih => exact ih (by omega)
  | odd _ ih => exact ih (by omega)

theorem crossing_at_one (c : Nat) : ∃ y, Cross 1 c y := by
  induction c with
  | zero => exact ⟨1, Cross.odd (t := 0) (Cross.last 1 2 (by decide))⟩
  | succ c ih =>
    obtain ⟨y, p⟩ := ih
    exact ⟨y, Cross.odd (t := 0) (Cross.even p)⟩

theorem crossing_of_hits {x} (h : Hits x) : ∀ c, ∃ y, Cross x c y := by
  induction h with
  | one => exact crossing_at_one
  | prev x _ ih =>
    intro c
    have split : (∃ t, x = 2*t) ∨ (∃ t, x = 2*t+1) := by
      by_cases he : x % 2 = 0
      · exact Or.inl ⟨x/2, by omega⟩
      · exact Or.inr ⟨x/2, by omega⟩
    rcases split with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · rw [te] at ih
      by_cases small : c < 3
      · exact ⟨t, Cross.last t c small⟩
      obtain ⟨d, rfl⟩ : ∃ d, c = d+3 := ⟨c-3, by omega⟩
      obtain ⟨y, p⟩ := ih d
      exact ⟨y, Cross.even p⟩
    · rw [to_eq] at ih
      obtain ⟨y, p⟩ := ih (c+2)
      exact ⟨y, Cross.odd p⟩

theorem small {x : Nat} (h : 0 < x) (s : x ≤ 8) : Hits x := by
  have h2 := Hits.prev 2 Hits.one
  have h4 := Hits.prev 4 h2
  have h8 := Hits.prev 8 h4
  have h5 := Hits.prev 5 h8
  have h3 := Hits.prev 3 h5
  have h6 := Hits.prev 6 h3
  have h7 := Hits.prev 7 (Hits.prev 11 (Hits.prev 17 (Hits.prev 26
    (Hits.prev 13 (Hits.prev 20 (Hits.prev 10 h5))))))
  have cases' : x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=7 ∨ x=8 := by omega
  rcases cases' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Hits.one
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8

theorem equivalence :
    (∀ x, 0 < x → Hits x) ↔ (∀ x, 0 < x → ∃ y, Cross x 0 y) := by
  constructor
  · exact fun allHit x hx => crossing_of_hits (allHit x hx) 0
  intro allCross x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro hx
    by_cases hs : x ≤ 8
    · exact small hx hs
    obtain ⟨y, p⟩ := allCross x hx
    exact trace p (ih y (drop (by omega) p) (positive p hx))

end Controlled
