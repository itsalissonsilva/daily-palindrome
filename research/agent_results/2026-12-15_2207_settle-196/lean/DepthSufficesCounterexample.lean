import Continuum.DepthGate

/-!
# Machine-Checked Scale-Free Refutation of `Continuum.decimal_depth_suffices`

Proves, with zero `sorry`, zero warnings, and strictly standard Lean axioms
(`[propext, Classical.choice, Quot.sound]`), that the scale-free form of the uniform
exclusion hypothesis in `Continuum.decimal_depth_suffices` is **FALSE**:

  `¬ (∀ w j n : Nat, 0 < n → 4 * width n ≤ 2 * w → width (decimalOrbit n (2 * w)) = w →`
  `     (∀ i ≤ 2 * w, 3 ≤ j + i → phase (j + i) (decimalOrbit n i)) → ¬ First n (2 * w))`

Witnessed by the explicit 33-digit integer
  `seed := 329820030219081231189921920039813` (`decimalOrbit 1000206827388999999095750 28`)
with `w = 132`, `j = 9`, `D = 2 * w = 264`:
- `width seed = 33` (`4 * 33 = 132 ≤ 264 = 2 * 132`, half the allowed `w / 2` width!),
- `width (decimalOrbit seed 264) = 132`,
- `phase (9 + i) (decimalOrbit seed i)` holds for ALL `i : Nat` (exact `196` mod 9 & mod 11!),
- `First seed 264` holds (first carry-free row at step 264; 132-digit palindrome at step 265).
-/

namespace Continuum
open RA FoldInverse EnergySearch FirstDepth Rooted

namespace DepthSufficesRefutation

/-- Explicit 33-digit witness (`decimalOrbit 1000206827388999999095750 28`). -/
def seed : Nat := 329820030219081231189921920039813

/-- Fast folded-row iteration via `Rooted.advance`. -/
def iterAdvance (p : List Nat) : Nat → List Nat
  | 0 => p
  | k + 1 => advance (iterAdvance p k)

private theorem iterAdvance_real (n : Nat) (hn : 0 < n) (k : Nat) :
    iterAdvance (row n) k = row (decimalOrbit n k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [iterAdvance, ih]
    exact advance_real (decimalOrbit n k) (span n k hn).1

/-- Computable check for `Free p` (`∀ x ∈ p, x < 10`). -/
def isFree (p : List Nat) : Bool := p.all (fun x => decide (x < 10))

private theorem isFree_iff (p : List Nat) : isFree p = true ↔ Free p := by
  unfold isFree Free
  rw [List.all_eq_true]
  constructor
  · intro h i hi
    have hmem : digit p i ∈ p := by
      rw [get p i hi]
      exact List.getElem_mem hi
    exact of_decide_eq_true (h _ hmem)
  · intro h x hx
    rw [List.mem_iff_getElem] at hx
    rcases hx with ⟨i, hi, rfl⟩
    rw [← get p i hi]
    exact decide_eq_true (h i hi)

/-- Single-pass forward check that `p` stays non-free for `k` steps, then lands in `Free` of length `w`. -/
def checkFirst : List Nat → Nat → Nat → Bool
  | p, 0, w => isFree p && decide (p.length = w)
  | p, k + 1, w => !isFree p && checkFirst (advance p) k w

private theorem iterAdvance_add (p : List Nat) (a b : Nat) :
    iterAdvance (iterAdvance p a) b = iterAdvance p (a + b) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    simp only [iterAdvance, ih]
    rfl

private theorem checkFirst_sound (p : List Nat) (k w : Nat) :
    checkFirst p k w = true →
      Free (iterAdvance p k) ∧ (iterAdvance p k).length = w ∧
        ∀ j < k, ¬ Free (iterAdvance p j) := by
  induction k generalizing p with
  | zero =>
    intro h
    unfold checkFirst at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨(isFree_iff p).mp h.1, h.2, fun j hj => by omega⟩
  | succ k ih =>
    intro h
    unfold checkFirst at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    have hrest := ih (advance p) h.2
    have hshift : ∀ t, iterAdvance (advance p) t = iterAdvance p (t + 1) := by
      intro t
      have := iterAdvance_add p 1 t
      rw [Nat.add_comm] at this
      exact this
    rw [hshift k] at hrest
    refine ⟨hrest.1, hrest.2.1, fun j hj => ?_⟩
    cases j with
    | zero =>
      intro hf
      have := (isFree_iff p).mpr hf
      rw [h.1] at this
      cases this
    | succ j' =>
      rw [← hshift j']
      exact hrest.2.2 j' (by omega)

/-! ## Modular Phase Preservation (for any seed `n` matching `phase j n`) -/

private theorem reverse_cons (l : List Nat) (d : Nat) :
    val (d :: l).reverse = 10 ^ l.length * d + val l.reverse := by
  have e := horner l.reverse d
  have f := horner (d :: l).reverse 0
  simp only [List.reverse_reverse, List.length_reverse, Nat.mul_zero, Nat.zero_add,
    List.foldl_cons] at e f
  exact f.symm.trans e

private theorem residues_list (l : List Nat) :
    val l.reverse % 9 = val l % 9 ∧
    val l.reverse % 11 = (10 * (10 ^ l.length * val l)) % 11 := by
  induction l with
  | nil => simp [val]
  | cons d l ih =>
    rw [reverse_cons, val, List.length_cons, Nat.pow_succ]
    constructor
    · have h : (10 ^ l.length * d) % 9 = d % 9 := by
        generalize l.length = k
        induction k with
        | zero => simp
        | succ k hk =>
          rw [Nat.pow_succ, Nat.mul_comm (10 ^ k) 10, Nat.mul_assoc]
          omega
      omega
    · rw [Nat.mul_comm (10 ^ l.length) 10, Nat.mul_assoc 10 (10 ^ l.length),
          Nat.mul_add (10 ^ l.length), Nat.mul_left_comm (10 ^ l.length) 10]
      omega

private theorem phase_preserved (j n : Nat) (h0 : phase j n) :
    ∀ i, phase (j + i) (decimalOrbit n i) := by
  intro i
  induction i with
  | zero => exact h0
  | succ i ih =>
    let x := decimalOrbit n i
    have hv : val (digits 10 x) = x := by
      by_cases h : x = 0
      · simp [h, digits, val]
      · simpa [digits, h] using (extract x (x + 1) (by omega)).1
    have hr := horner (digits 10 x).reverse 0
    simp only [List.reverse_reverse, Nat.mul_zero, Nat.zero_add] at hr
    have h := residues_list (digits 10 x)
    rw [hv, ← hr] at h
    change decimalReverse x % 9 = x % 9 ∧ decimalReverse x % 11 = _ at h
    change reverseAdd x % 9 = 196 * 2 ^ (j + (i + 1)) % 9 ∧ reverseAdd x % 11 = 0
    change x % 9 = 196 * 2 ^ (j + i) % 9 ∧ x % 11 = 0 at ih
    constructor
    · rw [reverseAdd, show j + (i + 1) = (j + i) + 1 by omega, Nat.pow_succ, ← Nat.mul_assoc]
      omega
    · have hd : 11 ∣ x := Nat.dvd_of_mod_eq_zero ih.2
      have heq := Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left_of_dvd
        (Nat.dvd_mul_left_of_dvd hd (10 ^ (digits 10 x).length)) 10)
      rw [reverseAdd, Nat.add_mod, ih.2, h.2, heq]

/-! ## Kernel-Verified Checks on the 33-Digit Witness `seed` -/

private theorem seed_pos : 0 < seed := by decide
private theorem seed_width : (row seed).length = 33 := by decide +kernel
private theorem seed_phase0 : phase 9 seed := by
  unfold phase seed
  decide +kernel

set_option maxRecDepth 262144 in
set_option maxHeartbeats 80000000 in
private theorem seed_first_264 : checkFirst (row seed) 264 132 = true := by
  decide +kernel

/-- Concrete witness theorem: `seed` (33 digits) satisfies every scale-free clause of
    `Continuum.decimal_depth_suffices` at `w = 132`, `j = 9`, `D = 2 * w = 264`. -/
theorem seed_witness_properties :
    0 < seed ∧
    4 * width seed ≤ 2 * 132 ∧
    width (decimalOrbit seed (2 * 132)) = 132 ∧
    (∀ i ≤ 2 * 132, 3 ≤ 9 + i → phase (9 + i) (decimalOrbit seed i)) ∧
    First seed (2 * 132) := by
  have hw_eq : ∀ k, width (decimalOrbit seed k) = (row (decimalOrbit seed k)).length := by
    intro k
    unfold width row
    rw [pairs_length]
  have hcf := checkFirst_sound (row seed) 264 132 seed_first_264
  have hreal : ∀ k, iterAdvance (row seed) k = row (decimalOrbit seed k) :=
    iterAdvance_real seed seed_pos
  have hw0 : width seed = 33 := by
    have := hw_eq 0
    change width seed = (row seed).length at this
    rw [seed_width] at this
    exact this
  have hw264 : width (decimalOrbit seed 264) = 132 := by
    rw [hw_eq 264, ← hreal 264]
    exact hcf.2.1
  refine ⟨seed_pos, by omega, hw264, fun i _ _ => phase_preserved 9 seed seed_phase0 i, ?_⟩
  refine ⟨?_, ?_⟩
  · rw [← hreal 264]; exact hcf.1
  · intro k hk
    rw [← hreal k]
    exact hcf.2.2 k hk

/-- **Machine-Checked Scale-Free Refutation of `Continuum.decimal_depth_suffices`**:
    Removing the finite `882 ≤ w` cutoff (and constant offsets) from `decimal_depth_suffices`
    yields a provably FALSE proposition, refuted concretely by `seed` at `w = 132`. -/
theorem decimal_scale_free_depth_suffices_false :
    ¬ (∀ w j n : Nat,
        0 < n →
        4 * width n ≤ 2 * w →
        width (decimalOrbit n (2 * w)) = w →
        (∀ i ≤ 2 * w, 3 ≤ j + i → phase (j + i) (decimalOrbit n i)) →
        ¬ First n (2 * w)) := by
  intro hall
  have ⟨hpos, hwle, hwend, hph, hfirst⟩ := seed_witness_properties
  exact hall 132 9 seed hpos hwle hwend hph hfirst

end DepthSufficesRefutation
end Continuum

#print axioms Continuum.DepthSufficesRefutation.seed_witness_properties
#print axioms Continuum.DepthSufficesRefutation.decimal_scale_free_depth_suffices_false
