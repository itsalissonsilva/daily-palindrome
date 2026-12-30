import Continuum.Window
namespace Continuum
open RA

private theorem reverse_cons (l : List Nat) (d : Nat) :
    val (d :: l).reverse = 10^l.length*d + val l.reverse := by
  have e := horner l.reverse d
  have f := horner (d::l).reverse 0
  simp only [List.reverse_reverse, List.length_reverse, Nat.mul_zero, Nat.zero_add,
    List.foldl_cons] at e f
  exact f.symm.trans e

private theorem residues (l : List Nat) :
    val l.reverse % 9 = val l % 9 ∧
    val l.reverse % 11 = (10 * (10^l.length * val l)) % 11 := by
  induction l with
  | nil => simp [val]
  | cons d l ih =>
    rw [reverse_cons, val, List.length_cons, Nat.pow_succ]
    constructor
    · have h : (10^l.length*d)%9 = d%9 := by
        generalize l.length = k
        induction k with
        | zero => simp
        | succ k hk =>
          rw [Nat.pow_succ, Nat.mul_comm (10^k) 10, Nat.mul_assoc]
          omega
      omega
    · rw [Nat.mul_comm (10^l.length) 10, Nat.mul_assoc 10 (10^l.length),
          Nat.mul_add (10^l.length), Nat.mul_left_comm (10^l.length) 10]
      omega

theorem decimal_orbit_residues (t : Nat) :
    decimalOrbit 196 t % 9 = (196 * 2^t)%9 ∧
    (3 ≤ t → decimalOrbit 196 t % 11 = 0) := by
  induction t with
  | zero => constructor <;> decide
  | succ t ih =>
    let n := decimalOrbit 196 t
    have hv : val (digits 10 n) = n := by
      by_cases h : n = 0
      · simp [h, digits, val]
      · simpa [digits, h] using (extract n (n+1) (by omega)).1
    have hr := horner (digits 10 n).reverse 0
    simp only [List.reverse_reverse, Nat.mul_zero, Nat.zero_add] at hr
    have h := residues (digits 10 n)
    rw [hv, ← hr] at h
    change decimalReverse n % 9 = n % 9 ∧ decimalReverse n % 11 = _ at h
    change reverseAdd n % 9 = _ ∧ (3 ≤ t+1 → reverseAdd n % 11 = 0)
    change n % 9 = _ ∧ (3 ≤ t → n % 11 = 0) at ih
    constructor
    · rw [reverseAdd, Nat.pow_succ, ← Nat.mul_assoc]
      omega
    · intro ht
      by_cases he : t = 2
      · subst t; decide +kernel
      have hz := ih.2 (by omega)
      have hd : 11 ∣ n := Nat.dvd_of_mod_eq_zero hz
      have heq := Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left_of_dvd
        (Nat.dvd_mul_left_of_dvd hd (10^(digits 10 n).length)) 10)
      rw [reverseAdd, Nat.add_mod, hz, h.2, heq]

/-- Two free low interior digits can realize every residue mod 99.
    Put this block opposite two zero columns to keep the addition carry-free. -/
theorem fill_residue (a k r : Nat) (hr : r < 99) :
    ∃ u : Nat, u < 99 ∧ (a + 10^k * u) % 99 = r := by
  have inv : ∀ d : Nat, (10^k * (10^k * d)) % 99 = d % 99 := by
    intro d
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.pow_succ, Nat.mul_comm (10^k) 10, Nat.mul_assoc 10,
          Nat.mul_assoc 10, Nat.mul_left_comm (10^k) 10]
      omega
  let d := r + 99 - a % 99
  refine ⟨(10^k * d) % 99, by omega, ?_⟩
  rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, inv]
  unfold d
  omega

theorem decimal_window_limits :
    (∀ t, decimalOrbit 196 t % 9 = (196 * 2^t)%9 ∧
      (3 ≤ t → decimalOrbit 196 t % 11 = 0)) ∧
    (∀ a k r : Nat, r < 99 → ∃ u : Nat, u < 99 ∧ (a + 10^k * u) % 99 = r) ∧
    (∀ safe : (Nat × List Nat × List Nat × Nat) × (Nat × List Nat × List Nat × Nat) → Prop, (∀ t, safe (history4 (decimalOrbit 196 t))) →
      (∀ n, safe (history4 n) → ¬ IsPalindrome 10 (reverseAdd (reverseAdd n))) → False) :=
  ⟨decimal_orbit_residues, fill_residue, no_window_rule⟩
end Continuum
