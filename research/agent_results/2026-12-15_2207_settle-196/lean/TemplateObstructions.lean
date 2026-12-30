import Continuum.GrowthCode

/-!
# Universal Regular-Template & Bulk-Independent Outer-Cycle Obstructions in Base 10

Machine-checks five universal, bulk-independent obstructions against regular self-reproducing
Base-10 Lychrel templates (zero `sorry`, zero warnings, strictly standard Lean axioms):

1. **`decimal_growth_zero_non_absorption`**:
   Under ANY growth step `x --G--> y`, if `row(x)[k] > 0` and `row(x)[k+1] = 0`, then
   `row(y)[k+1] > 0`. Thus a `0^k` bulk can NEVER absorb an outer defect under `G`.

2. **`decimal_growth_eighteen_non_absorption`**:
   Under ANY growth step `x --G--> y`, if `row(x)[k] < 18` and `row(x)[k+1] = 18`, then
   `row(y)[k+1] < 18`. Thus an `18^k` bulk can NEVER absorb an outer defect under `G`.

3. **`decimal_no_GGS_outer_cycle`**:
   No positive integer `n > 0` of ANY width can follow `GGS` (`G`, `G`, `S`) while preserving
   even its single leading pair-sum column `row(T^3 n)[0] = row(n)[0]`.

4. **`decimal_no_GS_outer_cycle`**:
   No positive integer `n > 0` of width `W ≥ 3` can follow `GS` (`G`, `S`) while preserving
   even its first THREE outer pair-sum columns `row(T^2 n)[i] = row(n)[i]` (`i < 3`) —
   completely ruling out Base-2 / Base-6 / Base-8 style `SG` self-reproducing templates in Base 10
   for ANY bulk or interior whatsoever.

5. **`decimal_no_GSS_outer_cycle`**:
   No positive integer `n > 0` of width `W ≥ 3` can follow `GSS` (`G`, `S`, `S`) while preserving
   even its first THREE outer pair-sum columns `row(T^3 n)[i] = row(n)[i]` (`i < 3`) —
   completely ruling out Base-4 / Base-11 style `SSG` self-reproducing templates in Base 10
   for ANY bulk or interior whatsoever.
-/

namespace Continuum
open RA FoldInverse EnergySearch

namespace TemplateObstructions

/-! ## Part 1: Universal Non-Absorption into `0` and `18` under Growth (`G`) -/

/-- Under any growth step `x --G--> reverseAdd x`, a nonzero column followed by `0`
    cannot be absorbed into `0` at column `k + 1`. -/
theorem decimal_growth_zero_non_absorption (x k : Nat) (hx : 0 < x)
    (hg : width x < width (reverseAdd x)) (hk : k + 1 < width x)
    (hpos : 0 < digit (row x) k) (hzero : digit (row x) (k + 1) = 0) :
    0 < digit (row (reverseAdd x)) (k + 1) := by
  obtain ⟨⟨r⟩, good, sym, _⟩ := real_run x hx
  have hplen : (pairs (digits 10 x)).length = (digits 10 x).length := pairs_length (digits 10 x)
  unfold width at hg hk
  have hsize := r.size
  have hbit_end := r.bit (pairs (digits 10 x)).length
  have hylen : (digits 10 (reverseAdd x)).length = (pairs (digits 10 x)).length + 1 := by omega
  have hk_lt : k < (pairs (digits 10 x)).length := by omega
  have hk1_lt : k + 1 < (pairs (digits 10 x)).length := by omega
  have hmir_k : (pairs (digits 10 x)).length - 1 - k < (pairs (digits 10 x)).length := by omega
  have hmir_k1 : (pairs (digits 10 x)).length - 1 - (k + 1) < (pairs (digits 10 x)).length := by omega
  -- Low side at k and k + 1
  have hcol_k := r.col k hk_lt
  have hcol_k1 := r.col (k + 1) hk1_lt
  -- High side at mirror(k+1) = L - 2 - k and mirror(k) = L - 1 - k
  have hcol_mk1 := r.col ((pairs (digits 10 x)).length - 1 - (k + 1)) hmir_k1
  rw [← sym (k + 1) hk1_lt,
      show (pairs (digits 10 x)).length - 1 - (k + 1) + 1 = (pairs (digits 10 x)).length - 1 - k by omega] at hcol_mk1
  have hcol_mk := r.col ((pairs (digits 10 x)).length - 1 - k) hmir_k
  rw [← sym k hk_lt] at hcol_mk
  have hp_le := (good k hk_lt).1
  have hck := r.bit k
  have hck1 := r.bit (k + 1)
  have hck2 : r.c (k + 1 + 1) ≤ 1 := r.bit (k + 1 + 1)
  have hcmk1 := r.bit ((pairs (digits 10 x)).length - 1 - (k + 1))
  have hcmk := r.bit ((pairs (digits 10 x)).length - 1 - k)
  have hcmk_out := r.bit ((pairs (digits 10 x)).length - 1 - k + 1)
  have hbd_k := r.bound k hk_lt
  have hbd_k1 := r.bound (k + 1) hk1_lt
  have hbd_mk1 := r.bound ((pairs (digits 10 x)).length - 1 - (k + 1)) hmir_k1
  have hbd_mk := r.bound ((pairs (digits 10 x)).length - 1 - k) hmir_k
  have hrow_y : digit (row (reverseAdd x)) (k + 1) =
      digit (digits 10 (reverseAdd x)) (k + 1) +
      digit (digits 10 (reverseAdd x)) ((pairs (digits 10 x)).length - 1 - k) := by
    unfold row
    rw [pair_at _ _ (by omega),
        show (digits 10 (reverseAdd x)).length - 1 - (k + 1) = (pairs (digits 10 x)).length - 1 - k by omega]
  unfold row at hpos hzero
  rw [hrow_y]
  have h1 : r.c ((pairs (digits 10 x)).length - 1 - k) = 0 := by omega
  have h2 : digit (digits 10 (reverseAdd x)) (k + 1) = r.c (k + 1) := by omega
  rw [h2]
  by_cases hrc : r.c (k + 1) = 0
  · rw [hrc] at hcol_k ⊢
    omega
  · omega

/-- Under any growth step `x --G--> reverseAdd x`, a `< 18` column followed by `18`
    cannot be absorbed into `18` at column `k + 1`. -/
theorem decimal_growth_eighteen_non_absorption (x k : Nat) (hx : 0 < x)
    (hg : width x < width (reverseAdd x)) (hk : k + 1 < width x)
    (hlt : digit (row x) k < 18) (h18 : digit (row x) (k + 1) = 18) :
    digit (row (reverseAdd x)) (k + 1) < 18 := by
  obtain ⟨⟨r⟩, good, sym, _⟩ := real_run x hx
  have hplen : (pairs (digits 10 x)).length = (digits 10 x).length := pairs_length (digits 10 x)
  unfold width at hg hk
  have hsize := r.size
  have hbit_end := r.bit (pairs (digits 10 x)).length
  have hylen : (digits 10 (reverseAdd x)).length = (pairs (digits 10 x)).length + 1 := by omega
  have hk_lt : k < (pairs (digits 10 x)).length := by omega
  have hk1_lt : k + 1 < (pairs (digits 10 x)).length := by omega
  have hmir_k : (pairs (digits 10 x)).length - 1 - k < (pairs (digits 10 x)).length := by omega
  have hmir_k1 : (pairs (digits 10 x)).length - 1 - (k + 1) < (pairs (digits 10 x)).length := by omega
  have hcol_k := r.col k hk_lt
  have hcol_k1 := r.col (k + 1) hk1_lt
  have hcol_mk1 := r.col ((pairs (digits 10 x)).length - 1 - (k + 1)) hmir_k1
  rw [← sym (k + 1) hk1_lt,
      show (pairs (digits 10 x)).length - 1 - (k + 1) + 1 = (pairs (digits 10 x)).length - 1 - k by omega] at hcol_mk1
  have hcol_mk := r.col ((pairs (digits 10 x)).length - 1 - k) hmir_k
  rw [← sym k hk_lt] at hcol_mk
  have hp_le := (good k hk_lt).1
  have hck := r.bit k
  have hck1 := r.bit (k + 1)
  have hck2 : r.c (k + 1 + 1) ≤ 1 := r.bit (k + 1 + 1)
  have hcmk1 := r.bit ((pairs (digits 10 x)).length - 1 - (k + 1))
  have hcmk := r.bit ((pairs (digits 10 x)).length - 1 - k)
  have hcmk_out := r.bit ((pairs (digits 10 x)).length - 1 - k + 1)
  have hbd_k := r.bound k hk_lt
  have hbd_k1 := r.bound (k + 1) hk1_lt
  have hbd_mk1 := r.bound ((pairs (digits 10 x)).length - 1 - (k + 1)) hmir_k1
  have hbd_mk := r.bound ((pairs (digits 10 x)).length - 1 - k) hmir_k
  have hrow_y : digit (row (reverseAdd x)) (k + 1) =
      digit (digits 10 (reverseAdd x)) (k + 1) +
      digit (digits 10 (reverseAdd x)) ((pairs (digits 10 x)).length - 1 - k) := by
    unfold row
    rw [pair_at _ _ (by omega),
        show (digits 10 (reverseAdd x)).length - 1 - (k + 1) = (pairs (digits 10 x)).length - 1 - k by omega]
  unfold row at hlt h18
  rw [hrow_y]
  have h1 : r.c ((pairs (digits 10 x)).length - 1 - k) = 1 := by omega
  have h2 : digit (digits 10 (reverseAdd x)) (k + 1) = 8 + r.c (k + 1) := by omega
  omega

/-! ## Part 2: Unified Per-Column `G` / `S` Trace Extraction -/

/-- Exact column-0 positivity of `row x` for any `x > 0`. -/
private theorem outer_pos (x : Nat) (hx : 0 < x) : 0 < digit (row x) 0 := by
  obtain ⟨_, good, sym, hlen⟩ := real_run x hx
  have hlast := (good ((pairs (digits 10 x)).length - 1) (by omega)).2 (by omega)
  have hs := sym 0 hlen
  rw [Nat.sub_zero] at hs
  unfold row
  omega

private theorem digit_row_le_18 (x : Nat) (hx : 0 < x) (i : Nat) (hi : i < width x) :
    digit (row x) i ≤ 18 := by
  obtain ⟨_, good, _, _⟩ := real_run x hx
  unfold row
  exact (good i (by rw [pairs_length]; exact hi)).1

/-- Exact per-column Stay transition relation `stayRel a b f e p q`. -/
def stayRel (a b f e p q : Nat) : Bool :=
  decide (p ≤ 18 ∧ a ≤ 1 ∧ b ≤ 1 ∧ f ≤ 1 ∧ e ≤ 1 ∧
    (p + a) / 10 = f ∧ (p + e) / 10 = b ∧ (p + a) % 10 + (p + e) % 10 = q)

/-- Exact per-column Growth transition relation `growRel a b h f e h' p q`. -/
def growRel (a b h f e h' p q : Nat) : Bool :=
  decide (p ≤ 18 ∧ a ≤ 1 ∧ b ≤ 1 ∧ f ≤ 1 ∧ e ≤ 1 ∧ h < 10 ∧ h' < 10 ∧
    (p + a) / 10 = f ∧ (p + e) / 10 = b ∧ (p + e) % 10 = h' ∧ (p + a) % 10 + h = q)

private theorem stay_trace (x : Nat) (hx : 0 < x) (hstay : width (reverseAdd x) = width x) :
    ∃ a b : Nat → Nat, a 0 = 0 ∧ b 0 = 0 ∧
      ∀ i < width x,
        stayRel (a i) (b i) (a (i + 1)) (b (i + 1))
          (digit (row x) i) (digit (row (reverseAdd x)) i) = true := by
  obtain ⟨⟨r⟩, good, sym, _⟩ := real_run x hx
  have hplen : (pairs (digits 10 x)).length = (digits 10 x).length := pairs_length (digits 10 x)
  have hylen : (digits 10 (reverseAdd x)).length = (digits 10 x).length := hstay
  have hcend : r.c (pairs (digits 10 x)).length = 0 := by
    have := r.size; have := r.bit (pairs (digits 10 x)).length; omega
  refine ⟨fun i => r.c i, fun i => r.c ((pairs (digits 10 x)).length - i), r.init, ?_, ?_⟩
  · dsimp only; rw [Nat.sub_zero]; exact hcend
  · intro i hi
    dsimp only
    unfold width at hi
    have hi' : i < (pairs (digits 10 x)).length := by omega
    have hmir : (pairs (digits 10 x)).length - 1 - i < (pairs (digits 10 x)).length := by omega
    have hcol_lo := r.col i hi'
    have hcol_hi := r.col ((pairs (digits 10 x)).length - 1 - i) hmir
    rw [← sym i hi', show (pairs (digits 10 x)).length - 1 - i + 1 = (pairs (digits 10 x)).length - i by omega] at hcol_hi
    have hp_le := (good i hi').1
    have ha := r.bit i
    have hb := r.bit ((pairs (digits 10 x)).length - i)
    have hf := r.bit (i + 1)
    have he := r.bit ((pairs (digits 10 x)).length - 1 - i)
    have hlo := r.bound i hi'
    have hhi := r.bound ((pairs (digits 10 x)).length - 1 - i) hmir
    have hq_eq : digit (row (reverseAdd x)) i =
        digit (digits 10 (reverseAdd x)) i + digit (digits 10 (reverseAdd x)) ((pairs (digits 10 x)).length - 1 - i) := by
      unfold row
      rw [pair_at _ _ (by omega),
          show (digits 10 (reverseAdd x)).length - 1 - i = (pairs (digits 10 x)).length - 1 - i by omega]
    unfold stayRel row
    rw [show (pairs (digits 10 x)).length - (i + 1) = (pairs (digits 10 x)).length - 1 - i by omega]
    simp only [decide_eq_true_eq]
    unfold row at hq_eq
    omega

private theorem grow_trace (x : Nat) (hx : 0 < x) (hg : width x < width (reverseAdd x)) :
    ∃ a b h : Nat → Nat, a 0 = 0 ∧ b 0 = 1 ∧ h 0 = 1 ∧
      ∀ i < width x,
        growRel (a i) (b i) (h i) (a (i + 1)) (b (i + 1)) (h (i + 1))
          (digit (row x) i) (digit (row (reverseAdd x)) i) = true := by
  obtain ⟨⟨r⟩, good, sym, _⟩ := real_run x hx
  have hplen : (pairs (digits 10 x)).length = (digits 10 x).length := pairs_length (digits 10 x)
  unfold width at hg
  have hsize := r.size
  have hbit_end := r.bit (pairs (digits 10 x)).length
  have hcend : r.c (pairs (digits 10 x)).length = 1 := by omega
  have hylen : (digits 10 (reverseAdd x)).length = (pairs (digits 10 x)).length + 1 := by omega
  refine ⟨fun i => r.c i,
          fun i => r.c ((pairs (digits 10 x)).length - i),
          fun i => digit (digits 10 (reverseAdd x)) ((pairs (digits 10 x)).length - i),
          r.init, ?_, ?_, ?_⟩
  · dsimp only; rw [Nat.sub_zero]; exact hcend
  · dsimp only; rw [Nat.sub_zero, r.last]; exact hcend
  · intro i hi
    dsimp only
    unfold width at hi
    have hi' : i < (pairs (digits 10 x)).length := by omega
    have hmir : (pairs (digits 10 x)).length - 1 - i < (pairs (digits 10 x)).length := by omega
    have hcol_lo := r.col i hi'
    have hcol_hi := r.col ((pairs (digits 10 x)).length - 1 - i) hmir
    rw [← sym i hi', show (pairs (digits 10 x)).length - 1 - i + 1 = (pairs (digits 10 x)).length - i by omega] at hcol_hi
    have hp_le := (good i hi').1
    have ha := r.bit i
    have hb := r.bit ((pairs (digits 10 x)).length - i)
    have hf := r.bit (i + 1)
    have he := r.bit ((pairs (digits 10 x)).length - 1 - i)
    have hlo := r.bound i hi'
    have hhi := r.bound ((pairs (digits 10 x)).length - 1 - i) hmir
    have hhi_prev : digit (digits 10 (reverseAdd x)) ((pairs (digits 10 x)).length - i) < 10 := by
      cases i with
      | zero => rw [Nat.sub_zero, r.last]; omega
      | succ j =>
        rw [show (pairs (digits 10 x)).length - (j + 1) = (pairs (digits 10 x)).length - 1 - j by omega]
        exact r.bound ((pairs (digits 10 x)).length - 1 - j) (by omega)
    have hq_eq : digit (row (reverseAdd x)) i =
        digit (digits 10 (reverseAdd x)) i + digit (digits 10 (reverseAdd x)) ((pairs (digits 10 x)).length - i) := by
      unfold row
      rw [pair_at _ _ (by omega),
          show (digits 10 (reverseAdd x)).length - 1 - i = (pairs (digits 10 x)).length - i by omega]
    unfold growRel row
    rw [show (pairs (digits 10 x)).length - (i + 1) = (pairs (digits 10 x)).length - 1 - i by omega]
    simp only [decide_eq_true_eq]
    unfold row at hq_eq
    omega

/-! ## Part 3: Bulk-Independent Outer-Cycle Exclusions for `GGS`, `GS`, and `GSS` -/

/-- Compact column-0 check for `GGS`: only `18 * 2 * 2 * 2 = 144` branches! -/
def ggsCol0List : List Nat :=
  (List.range 19).flatMap fun p0 =>
    if p0 = 0 then [] else
    let p1 := (p0 + 0) % 10 + 1
    if p1 > 18 ∨ p1 = 0 then [] else
    let p2 := (p1 + 0) % 10 + 1
    if p2 > 18 ∨ p2 = 0 then [] else
    let l2 := (p2 + 0) % 10
    (List.range 2).flatMap fun e0 =>
      if (p0 + e0) / 10 = 1 then
        (List.range 2).flatMap fun e1 =>
          if (p1 + e1) / 10 = 1 then
            (List.range 2).filterMap fun e2 =>
              if (p2 + e2) / 10 = 0 ∧ l2 + (p2 + e2) % 10 = p0 then some p0 else none
          else []
      else []

private theorem ggsCol0_empty : ggsCol0List = [] := by decide +kernel

/-- **No Base-10 `GGS` Outer Cycle (Even at Column 0!)**:
    No positive integer `n > 0` of any width can follow `G`, `G`, `S` and return to the same
    leading pair-sum `digit (row (decimalOrbit n 3)) 0 = digit (row n) 0`. -/
theorem decimal_no_GGS_outer_cycle (n : Nat) (hn : 0 < n)
    (hg0 : width n < width (decimalOrbit n 1))
    (hg1 : width (decimalOrbit n 1) < width (decimalOrbit n 2))
    (hs2 : width (decimalOrbit n 3) = width (decimalOrbit n 2))
    (hret : digit (row (decimalOrbit n 3)) 0 = digit (row n) 0) :
    False := by
  have h1 : 0 < decimalOrbit n 1 := (span n 1 hn).1
  have h2 : 0 < decimalOrbit n 2 := (span n 2 hn).1
  have hw0 : 0 < width n := by
    obtain ⟨_, _, _, hp⟩ := real_run n hn
    unfold width; rw [← pairs_length]; exact hp
  have hw1 : 0 < width (decimalOrbit n 1) := by omega
  have hw2 : 0 < width (decimalOrbit n 2) := by omega
  obtain ⟨a0, b0, hh0, ha0, hb0, hhh0, htr0⟩ := grow_trace n hn hg0
  obtain ⟨a1, b1, hh1, ha1, hb1, hhh1, htr1⟩ := grow_trace (decimalOrbit n 1) h1 hg1
  obtain ⟨a2, b2, ha2, hb2, htr2⟩ := stay_trace (decimalOrbit n 2) h2 hs2
  have t0 := htr0 0 hw0; rw [ha0, hb0, hhh0] at t0
  change growRel 0 1 1 (a0 1) (b0 1) (hh0 1) (digit (row n) 0) (digit (row (decimalOrbit n 1)) 0) = true at t0
  have t1 := htr1 0 hw1; rw [ha1, hb1, hhh1] at t1
  change growRel 0 1 1 (a1 1) (b1 1) (hh1 1) (digit (row (decimalOrbit n 1)) 0) (digit (row (decimalOrbit n 2)) 0) = true at t1
  have t2 := htr2 0 hw2; rw [ha2, hb2] at t2
  change stayRel 0 0 (a2 1) (b2 1) (digit (row (decimalOrbit n 2)) 0) (digit (row (decimalOrbit n 3)) 0) = true at t2
  rw [hret] at t2
  unfold growRel at t0 t1; simp only [decide_eq_true_eq] at t0 t1
  unfold stayRel at t2; simp only [decide_eq_true_eq] at t2
  have hp0_pos := outer_pos n hn
  have hp1_pos := outer_pos (decimalOrbit n 1) h1
  have hp2_pos := outer_pos (decimalOrbit n 2) h2
  have hmem : digit (row n) 0 ∈ ggsCol0List := by
    unfold ggsCol0List
    rw [List.mem_flatMap]
    refine ⟨digit (row n) 0, List.mem_range.mpr (by omega), ?_⟩
    rw [ite_eq_right (by omega)]
    have hp1_eq : (digit (row n) 0 + 0) % 10 + 1 = digit (row (decimalOrbit n 1)) 0 := t0.2.2.2.2.2.2.2.2.2.2
    rw [ite_eq_right (by rw [hp1_eq]; omega)]
    have hp2_eq : ((digit (row n) 0 + 0) % 10 + 1 + 0) % 10 + 1 = digit (row (decimalOrbit n 2)) 0 := by
      rw [hp1_eq]; exact t1.2.2.2.2.2.2.2.2.2.2
    rw [ite_eq_right (by rw [hp2_eq]; omega)]
    rw [List.mem_flatMap]
    refine ⟨b0 1, List.mem_range.mpr (by omega), ?_⟩
    rw [ite_eq_left (by omega)]
    rw [List.mem_flatMap]
    refine ⟨b1 1, List.mem_range.mpr (by omega), ?_⟩
    rw [ite_eq_left (by rw [hp1_eq]; omega)]
    rw [List.mem_filterMap]
    refine ⟨b2 1, List.mem_range.mpr (by omega), ?_⟩
    rw [ite_eq_left (by rw [hp2_eq]; omega)]
  rw [ggsCol0_empty] at hmem
  cases hmem

/-- One-column transition list for the `GS` transducer state `(a0, b0, h0, a1, b1)`. -/
def gsColStep (st : Nat × Nat × Nat × Nat × Nat) (isCol0 : Bool) :
    List (Nat × Nat × Nat × Nat × Nat) :=
  let (a0, b0, h0, a1, b1) := st
  (List.range 19).flatMap fun p0 =>
    if isCol0 ∧ p0 = 0 then [] else
    let f0 := (p0 + a0) / 10
    let l0 := (p0 + a0) % 10
    let p1 := l0 + h0
    if p1 > 18 ∨ (isCol0 ∧ p1 = 0) then [] else
    let f1 := (p1 + a1) / 10
    let l1 := (p1 + a1) % 10
    (List.range 2).flatMap fun e0 =>
      if (p0 + e0) / 10 = b0 then
        let h0' := (p0 + e0) % 10
        (List.range 2).filterMap fun e1 =>
          if (p1 + e1) / 10 = b1 ∧ l1 + (p1 + e1) % 10 = p0 then
            some (f0, e0, h0', f1, e1)
          else none
      else []

private theorem gsColStep_sound (a0 b0 h0 f0 e0 h0' a1 b1 f1 e1 p0 p1 : Nat) (isCol0 : Bool)
    (hpos : isCol0 = true → 0 < p0 ∧ 0 < p1)
    (hg : growRel a0 b0 h0 f0 e0 h0' p0 p1 = true)
    (hs : stayRel a1 b1 f1 e1 p1 p0 = true) :
    (f0, e0, h0', f1, e1) ∈ gsColStep (a0, b0, h0, a1, b1) isCol0 := by
  unfold growRel at hg; simp only [decide_eq_true_eq] at hg
  unfold stayRel at hs; simp only [decide_eq_true_eq] at hs
  unfold gsColStep
  rw [List.mem_flatMap]
  refine ⟨p0, List.mem_range.mpr (by omega), ?_⟩
  have hnot0 : ¬ (isCol0 = true ∧ p0 = 0) := by
    intro h; have := (hpos h.1).1; omega
  rw [ite_eq_right hnot0]
  have hp1_eq : (p0 + a0) % 10 + h0 = p1 := hg.2.2.2.2.2.2.2.2.2.2
  have hnot1 : ¬ ((p0 + a0) % 10 + h0 > 18 ∨ isCol0 = true ∧ (p0 + a0) % 10 + h0 = 0) := by
    rw [hp1_eq]; intro h; rcases h with h | h
    · omega
    · have := (hpos h.1).2; omega
  rw [ite_eq_right hnot1]
  rw [List.mem_flatMap]
  refine ⟨e0, List.mem_range.mpr (by omega), ?_⟩
  rw [ite_eq_left (by omega)]
  rw [List.mem_filterMap]
  refine ⟨e1, List.mem_range.mpr (by omega), ?_⟩
  rw [ite_eq_left (by rw [hp1_eq]; omega)]
  congr 1
  simp only [Prod.mk.injEq]
  refine ⟨hg.2.2.2.2.2.2.2.1, trivial, hg.2.2.2.2.2.2.2.2.2.1, ?_, trivial⟩
  rw [hp1_eq]; exact hs.2.2.2.2.2.1

/-- Kernel-verified exact DAG-depth-2 kill for Base-10 `GS`: ZERO valid 3-column paths! -/
private theorem gs_3col_empty :
    ((gsColStep (0, 1, 1, 0, 0) true).flatMap fun s1 =>
      (gsColStep s1 false).flatMap fun s2 =>
        gsColStep s2 false) = [] := by
  decide +kernel

/-- **No Base-10 `GS` Self-Reproducing Outer Prefix (Bulk-Independent!)**:
    No positive integer `n > 0` of width `W ≥ 3` can follow `G`, `S` while preserving even
    its first THREE outer pair-sum columns `i = 0, 1, 2`. -/
theorem decimal_no_GS_outer_cycle (n : Nat) (hn : 0 < n) (hw : 3 ≤ width n)
    (hg0 : width n < width (decimalOrbit n 1))
    (hs1 : width (decimalOrbit n 2) = width (decimalOrbit n 1))
    (hret : ∀ i < 3, digit (row (decimalOrbit n 2)) i = digit (row n) i) :
    False := by
  have h1 : 0 < decimalOrbit n 1 := (span n 1 hn).1
  obtain ⟨a0, b0, hh0, ha0, hb0, hhh0, htr0⟩ := grow_trace n hn hg0
  obtain ⟨a1, b1, ha1, hb1, htr1⟩ := stay_trace (decimalOrbit n 1) h1 hs1
  have s1_mem : (a0 1, b0 1, hh0 1, a1 1, b1 1) ∈ gsColStep (0, 1, 1, 0, 0) true := by
    have t0 := htr0 0 (by omega); rw [ha0, hb0, hhh0] at t0
    change growRel 0 1 1 (a0 1) (b0 1) (hh0 1) (digit (row n) 0) (digit (row (decimalOrbit n 1)) 0) = true at t0
    have t1 := htr1 0 (by omega); rw [ha1, hb1] at t1
    change stayRel 0 0 (a1 1) (b1 1) (digit (row (decimalOrbit n 1)) 0) (digit (row (decimalOrbit n 2)) 0) = true at t1
    rw [hret 0 (by decide)] at t1
    exact gsColStep_sound _ _ _ _ _ _ _ _ _ _ _ _ true
      (fun _ => ⟨outer_pos n hn, outer_pos (decimalOrbit n 1) h1⟩) t0 t1
  have s2_mem : (a0 2, b0 2, hh0 2, a1 2, b1 2) ∈ gsColStep (a0 1, b0 1, hh0 1, a1 1, b1 1) false := by
    have t0 := htr0 1 (by omega)
    change growRel (a0 1) (b0 1) (hh0 1) (a0 2) (b0 2) (hh0 2) (digit (row n) 1) (digit (row (decimalOrbit n 1)) 1) = true at t0
    have t1 := htr1 1 (by omega)
    change stayRel (a1 1) (b1 1) (a1 2) (b1 2) (digit (row (decimalOrbit n 1)) 1) (digit (row (decimalOrbit n 2)) 1) = true at t1
    rw [hret 1 (by decide)] at t1
    exact gsColStep_sound _ _ _ _ _ _ _ _ _ _ _ _ false (fun h => by cases h) t0 t1
  have s3_mem : (a0 3, b0 3, hh0 3, a1 3, b1 3) ∈ gsColStep (a0 2, b0 2, hh0 2, a1 2, b1 2) false := by
    have t0 := htr0 2 (by omega)
    change growRel (a0 2) (b0 2) (hh0 2) (a0 3) (b0 3) (hh0 3) (digit (row n) 2) (digit (row (decimalOrbit n 1)) 2) = true at t0
    have t1 := htr1 2 (by omega)
    change stayRel (a1 2) (b1 2) (a1 3) (b1 3) (digit (row (decimalOrbit n 1)) 2) (digit (row (decimalOrbit n 2)) 2) = true at t1
    rw [hret 2 (by decide)] at t1
    exact gsColStep_sound _ _ _ _ _ _ _ _ _ _ _ _ false (fun h => by cases h) t0 t1
  have hmem : (a0 3, b0 3, hh0 3, a1 3, b1 3) ∈
      ((gsColStep (0, 1, 1, 0, 0) true).flatMap fun s1 =>
        (gsColStep s1 false).flatMap fun s2 =>
          gsColStep s2 false) := by
    rw [List.mem_flatMap]
    refine ⟨(a0 1, b0 1, hh0 1, a1 1, b1 1), s1_mem, ?_⟩
    rw [List.mem_flatMap]
    exact ⟨(a0 2, b0 2, hh0 2, a1 2, b1 2), s2_mem, s3_mem⟩
  rw [gs_3col_empty] at hmem
  cases hmem

/-- One-column transition list for the `GSS` transducer state `(a0, b0, h0, a1, b1, a2, b2)`. -/
def gssColStep (st : Nat × Nat × Nat × Nat × Nat × Nat × Nat) (isCol0 : Bool) :
    List (Nat × Nat × Nat × Nat × Nat × Nat × Nat) :=
  let (a0, b0, h0, a1, b1, a2, b2) := st
  (List.range 19).flatMap fun p0 =>
    if isCol0 ∧ p0 = 0 then [] else
    let f0 := (p0 + a0) / 10
    let l0 := (p0 + a0) % 10
    let p1 := l0 + h0
    if p1 > 18 ∨ (isCol0 ∧ p1 = 0) then [] else
    let f1 := (p1 + a1) / 10
    let l1 := (p1 + a1) % 10
    (List.range 2).flatMap fun e0 =>
      if (p0 + e0) / 10 = b0 then
        let h0' := (p0 + e0) % 10
        (List.range 2).flatMap fun e1 =>
          if (p1 + e1) / 10 = b1 then
            let p2 := l1 + (p1 + e1) % 10
            if p2 > 18 ∨ (isCol0 ∧ p2 = 0) then [] else
            let f2 := (p2 + a2) / 10
            let l2 := (p2 + a2) % 10
            (List.range 2).filterMap fun e2 =>
              if (p2 + e2) / 10 = b2 ∧ l2 + (p2 + e2) % 10 = p0 then
                some (f0, e0, h0', f1, e1, f2, e2)
              else none
          else []
      else []

private theorem gssColStep_sound (a0 b0 h0 f0 e0 h0' a1 b1 f1 e1 a2 b2 f2 e2 p0 p1 p2 : Nat)
    (isCol0 : Bool)
    (hpos : isCol0 = true → 0 < p0 ∧ 0 < p1 ∧ 0 < p2)
    (hg : growRel a0 b0 h0 f0 e0 h0' p0 p1 = true)
    (hs1 : stayRel a1 b1 f1 e1 p1 p2 = true)
    (hs2 : stayRel a2 b2 f2 e2 p2 p0 = true) :
    (f0, e0, h0', f1, e1, f2, e2) ∈ gssColStep (a0, b0, h0, a1, b1, a2, b2) isCol0 := by
  unfold growRel at hg; simp only [decide_eq_true_eq] at hg
  unfold stayRel at hs1 hs2; simp only [decide_eq_true_eq] at hs1 hs2
  unfold gssColStep
  rw [List.mem_flatMap]
  refine ⟨p0, List.mem_range.mpr (by omega), ?_⟩
  have hnot0 : ¬ (isCol0 = true ∧ p0 = 0) := by
    intro h; have := (hpos h.1).1; omega
  rw [ite_eq_right hnot0]
  have hp1_eq : (p0 + a0) % 10 + h0 = p1 := hg.2.2.2.2.2.2.2.2.2.2
  have hnot1 : ¬ ((p0 + a0) % 10 + h0 > 18 ∨ isCol0 = true ∧ (p0 + a0) % 10 + h0 = 0) := by
    rw [hp1_eq]; intro h; rcases h with h | h
    · omega
    · have := (hpos h.1).2.1; omega
  rw [ite_eq_right hnot1]
  rw [List.mem_flatMap]
  refine ⟨e0, List.mem_range.mpr (by omega), ?_⟩
  rw [ite_eq_left (by omega)]
  rw [List.mem_flatMap]
  refine ⟨e1, List.mem_range.mpr (by omega), ?_⟩
  rw [ite_eq_left (by rw [hp1_eq]; omega)]
  have hp2_eq : ((p0 + a0) % 10 + h0 + a1) % 10 + ((p0 + a0) % 10 + h0 + e1) % 10 = p2 := by
    rw [hp1_eq]; exact hs1.2.2.2.2.2.2.2
  have hnot2 : ¬ (((p0 + a0) % 10 + h0 + a1) % 10 + ((p0 + a0) % 10 + h0 + e1) % 10 > 18 ∨
      isCol0 = true ∧ ((p0 + a0) % 10 + h0 + a1) % 10 + ((p0 + a0) % 10 + h0 + e1) % 10 = 0) := by
    rw [hp2_eq]; intro h; rcases h with h | h
    · omega
    · have := (hpos h.1).2.2; omega
  rw [ite_eq_right hnot2]
  rw [List.mem_filterMap]
  refine ⟨e2, List.mem_range.mpr (by omega), ?_⟩
  rw [ite_eq_left (by rw [hp2_eq]; omega)]
  congr 1
  simp only [Prod.mk.injEq]
  refine ⟨hg.2.2.2.2.2.2.2.1, trivial, hg.2.2.2.2.2.2.2.2.2.1, ?_, trivial, ?_, trivial⟩
  · rw [hp1_eq]; exact hs1.2.2.2.2.2.1
  · rw [hp2_eq]; exact hs2.2.2.2.2.2.1

/-- Kernel-verified exact DAG-depth-2 kill for Base-10 `GSS`: ZERO valid 3-column paths! -/
private theorem gss_3col_empty :
    ((gssColStep (0, 1, 1, 0, 0, 0, 0) true).flatMap fun s1 =>
      (gssColStep s1 false).flatMap fun s2 =>
        gssColStep s2 false) = [] := by
  decide +kernel

/-- **No Base-10 `GSS` Self-Reproducing Outer Prefix (Bulk-Independent!)**:
    No positive integer `n > 0` of width `W ≥ 3` can follow `G`, `S`, `S` while preserving even
    its first THREE outer pair-sum columns `i = 0, 1, 2`. -/
theorem decimal_no_GSS_outer_cycle (n : Nat) (hn : 0 < n) (hw : 3 ≤ width n)
    (hg0 : width n < width (decimalOrbit n 1))
    (hs1 : width (decimalOrbit n 2) = width (decimalOrbit n 1))
    (hs2 : width (decimalOrbit n 3) = width (decimalOrbit n 2))
    (hret : ∀ i < 3, digit (row (decimalOrbit n 3)) i = digit (row n) i) :
    False := by
  have h1 : 0 < decimalOrbit n 1 := (span n 1 hn).1
  have h2 : 0 < decimalOrbit n 2 := (span n 2 hn).1
  obtain ⟨a0, b0, hh0, ha0, hb0, hhh0, htr0⟩ := grow_trace n hn hg0
  obtain ⟨a1, b1, ha1, hb1, htr1⟩ := stay_trace (decimalOrbit n 1) h1 hs1
  obtain ⟨a2, b2, ha2, hb2, htr2⟩ := stay_trace (decimalOrbit n 2) h2 hs2
  have s1_mem : (a0 1, b0 1, hh0 1, a1 1, b1 1, a2 1, b2 1) ∈ gssColStep (0, 1, 1, 0, 0, 0, 0) true := by
    have t0 := htr0 0 (by omega); rw [ha0, hb0, hhh0] at t0
    change growRel 0 1 1 (a0 1) (b0 1) (hh0 1) (digit (row n) 0) (digit (row (decimalOrbit n 1)) 0) = true at t0
    have t1 := htr1 0 (by omega); rw [ha1, hb1] at t1
    change stayRel 0 0 (a1 1) (b1 1) (digit (row (decimalOrbit n 1)) 0) (digit (row (decimalOrbit n 2)) 0) = true at t1
    have t2 := htr2 0 (by omega); rw [ha2, hb2] at t2
    change stayRel 0 0 (a2 1) (b2 1) (digit (row (decimalOrbit n 2)) 0) (digit (row (decimalOrbit n 3)) 0) = true at t2
    rw [hret 0 (by decide)] at t2
    exact gssColStep_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ true
      (fun _ => ⟨outer_pos n hn, outer_pos (decimalOrbit n 1) h1, outer_pos (decimalOrbit n 2) h2⟩)
      t0 t1 t2
  have s2_mem : (a0 2, b0 2, hh0 2, a1 2, b1 2, a2 2, b2 2) ∈
      gssColStep (a0 1, b0 1, hh0 1, a1 1, b1 1, a2 1, b2 1) false := by
    have t0 := htr0 1 (by omega)
    change growRel (a0 1) (b0 1) (hh0 1) (a0 2) (b0 2) (hh0 2) (digit (row n) 1) (digit (row (decimalOrbit n 1)) 1) = true at t0
    have t1 := htr1 1 (by omega)
    change stayRel (a1 1) (b1 1) (a1 2) (b1 2) (digit (row (decimalOrbit n 1)) 1) (digit (row (decimalOrbit n 2)) 1) = true at t1
    have t2 := htr2 1 (by omega)
    change stayRel (a2 1) (b2 1) (a2 2) (b2 2) (digit (row (decimalOrbit n 2)) 1) (digit (row (decimalOrbit n 3)) 1) = true at t2
    rw [hret 1 (by decide)] at t2
    exact gssColStep_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ false (fun h => by cases h) t0 t1 t2
  have s3_mem : (a0 3, b0 3, hh0 3, a1 3, b1 3, a2 3, b2 3) ∈
      gssColStep (a0 2, b0 2, hh0 2, a1 2, b1 2, a2 2, b2 2) false := by
    have t0 := htr0 2 (by omega)
    change growRel (a0 2) (b0 2) (hh0 2) (a0 3) (b0 3) (hh0 3) (digit (row n) 2) (digit (row (decimalOrbit n 1)) 2) = true at t0
    have t1 := htr1 2 (by omega)
    change stayRel (a1 2) (b1 2) (a1 3) (b1 3) (digit (row (decimalOrbit n 1)) 2) (digit (row (decimalOrbit n 2)) 2) = true at t1
    have t2 := htr2 2 (by omega)
    change stayRel (a2 2) (b2 2) (a2 3) (b2 3) (digit (row (decimalOrbit n 2)) 2) (digit (row (decimalOrbit n 3)) 2) = true at t2
    rw [hret 2 (by decide)] at t2
    exact gssColStep_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ false (fun h => by cases h) t0 t1 t2
  have hmem : (a0 3, b0 3, hh0 3, a1 3, b1 3, a2 3, b2 3) ∈
      ((gssColStep (0, 1, 1, 0, 0, 0, 0) true).flatMap fun s1 =>
        (gssColStep s1 false).flatMap fun s2 =>
          gssColStep s2 false) := by
    rw [List.mem_flatMap]
    refine ⟨(a0 1, b0 1, hh0 1, a1 1, b1 1, a2 1, b2 1), s1_mem, ?_⟩
    rw [List.mem_flatMap]
    exact ⟨(a0 2, b0 2, hh0 2, a1 2, b1 2, a2 2, b2 2), s2_mem, s3_mem⟩
  rw [gss_3col_empty] at hmem
  cases hmem

end TemplateObstructions
end Continuum

#print axioms Continuum.TemplateObstructions.decimal_growth_zero_non_absorption
#print axioms Continuum.TemplateObstructions.decimal_growth_eighteen_non_absorption
#print axioms Continuum.TemplateObstructions.decimal_no_GGS_outer_cycle
#print axioms Continuum.TemplateObstructions.decimal_no_GS_outer_cycle
#print axioms Continuum.TemplateObstructions.decimal_no_GSS_outer_cycle
