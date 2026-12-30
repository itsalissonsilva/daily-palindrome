import Continuum.Criterion
import Continuum.PrefixFamily

/-!
Line 3 — Carry Dynamics: Exact Overflow-Palindrome Structure, Two-Column Strong Witness,
and Contiguous Block Transition Law.

All results are proved unconditionally for all positive decimal integers and all widths.
-/
namespace Continuum.Research.Line3

open Continuum Continuum.RA

/-- Exact 8 four-digit prefixes achievable by an overflow palindrome (Ando Case II).
    In particular, 10 of the 18 P196 `leadone` prefixes (1102, 1110, 1120, 1121, 1122,
    1200, 1201, 1202, 1212, 1220) can never arise from an overflow palindrome. -/
def ValidOverflowPrefix4 (a b c d : Nat) : Prop :=
  (a = 1 ∧ b = 1 ∧ c = 0 ∧ d = 0) ∨
  (a = 1 ∧ b = 1 ∧ c = 0 ∧ d = 1) ∨
  (a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1) ∨
  (a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 2) ∨
  (a = 1 ∧ b = 2 ∧ c = 1 ∧ d = 0) ∨
  (a = 1 ∧ b = 2 ∧ c = 1 ∧ d = 1) ∨
  (a = 1 ∧ b = 2 ∧ c = 2 ∧ d = 1) ∨
  (a = 1 ∧ b = 2 ∧ c = 2 ∧ d = 2)

/-- Every overflow palindrome has digits `y_i = c_i + c_{i+1}` with `c_0 = 0`, `c_1 = 1`,
    and `p_i = 11 * c_{i+1}`. -/
private theorem special_run_digits {p y : List Nat} (r : Run p y 0) (good : Good p)
    (sym : Sym p) (pos : 0 < p.length) (sp : Special p) :
    r.c p.length = 1 ∧
    r.c 1 = 1 ∧
    (∀ i < p.length, digit p i = 11 * r.c (i + 1) ∧ digit y i = r.c i + r.c (i + 1)) := by
  have eq : ∀ i < p.length, digit p i = 11 * r.c (i + 1) ∧
      digit y i = r.c i + r.c (i + 1) := by
    intro i hi
    have hsp := sp i hi
    have hcol := r.col i hi
    have hbd := r.bound i hi
    have hb1 := r.bit i
    have hb2 := r.bit (i + 1)
    omega
  have hlast_pos := (good (p.length - 1) (by omega)).2 (by omega)
  have hlast_eq := (eq (p.length - 1) (by omega)).1
  rw [Nat.sub_add_cancel pos] at hlast_eq
  have hcL : r.c p.length = 1 := by
    have := r.bit p.length
    omega
  have h0_sym := sym 0 pos
  rw [Nat.sub_zero] at h0_sym
  have h0_eq := (eq 0 pos).1
  have hc1 : r.c 1 = 1 := by
    have := r.bit 1
    omega
  exact ⟨hcL, hc1, eq⟩

/-- Theorem 3.2 (Overflow Palindrome 4-Digit Prefix Classification):
    Any overflow palindrome of length ≥ 4 has first four digits in the exact 8-element set
    `{1100, 1101, 1111, 1112, 1210, 1211, 1221, 1222}`. -/
theorem overflow_palindrome_prefix4 (n : Nat) (hn : 0 < n)
    (sp : Special (pairs (digits 10 n)))
    (hlen : 4 ≤ (digits 10 (reverseAdd n)).length) :
    let y := digits 10 (reverseAdd n)
    ValidOverflowPrefix4 (front y 0) (front y 1) (front y 2) (front y 3) := by
  obtain ⟨⟨r⟩, good, sym, pos⟩ := real_run n hn
  have hpal : digits 10 (reverseAdd n) = (digits 10 (reverseAdd n)).reverse :=
    special_pal r sym good pos sp
  obtain ⟨hcL, hc1, eq⟩ := special_run_digits r good sym pos sp
  have hs := r.size
  have hp3 : 3 ≤ (pairs (digits 10 n)).length := by omega
  have symY := (symmetric_iff (digits 10 (reverseAdd n))).mp hpal
  have hf0 : front (digits 10 (reverseAdd n)) 0 = digit (digits 10 (reverseAdd n)) 0 := by
    unfold front; exact (symY 0 (by omega)).symm
  have hf1 : front (digits 10 (reverseAdd n)) 1 = digit (digits 10 (reverseAdd n)) 1 := by
    unfold front; exact (symY 1 (by omega)).symm
  have hf2 : front (digits 10 (reverseAdd n)) 2 = digit (digits 10 (reverseAdd n)) 2 := by
    unfold front; exact (symY 2 (by omega)).symm
  have hf3 : front (digits 10 (reverseAdd n)) 3 = digit (digits 10 (reverseAdd n)) 3 := by
    unfold front; exact (symY 3 (by omega)).symm
  have d0 := (eq 0 (by omega)).2
  have d1 := (eq 1 (by omega)).2
  have d2 := (eq 2 (by omega)).2
  have hz := r.init
  have hb2 := r.bit 2
  have hb3 := r.bit 3
  -- Distinguish length = 4 (p.length = 3, where digit y 3 = c 3 = 1) vs length ≥ 5 (p.length ≥ 4)
  by_cases hlen4 : (pairs (digits 10 n)).length = 3
  · have dy3 : digit (digits 10 (reverseAdd n)) 3 = r.c 3 := by
      rw [← hlen4]; exact r.last
    have hc3 : r.c 3 = 1 := by rw [← hlen4]; exact hcL
    dsimp only
    rw [hf0, hf1, hf2, hf3]
    unfold ValidOverflowPrefix4
    rcases (show r.c 2 = 0 ∨ r.c 2 = 1 by omega) with h2 | h2 <;> omega
  · have d3 := (eq 3 (by omega)).2
    have hb4 := r.bit 4
    dsimp only
    rw [hf0, hf1, hf2, hf3]
    unfold ValidOverflowPrefix4
    rcases (show r.c 2 = 0 ∨ r.c 2 = 1 by omega) with h2 | h2 <;>
    rcases (show r.c 3 = 0 ∨ r.c 3 = 1 by omega) with h3 | h3 <;>
    rcases (show r.c 4 = 0 ∨ r.c 4 = 1 by omega) with h4 | h4 <;> omega

/-- Corollary: If `reverseAdd n` is a palindrome of length ≥ 4 whose 4-digit prefix is NOT
    in `ValidOverflowPrefix4`, then the last step `n → reverseAdd n` MUST be carry-free. -/
theorem carry_free_of_non_overflow_prefix4 (n : Nat) (hn : 0 < n)
    (hpal : IsPalindrome 10 (reverseAdd n))
    (hlen : 4 ≤ (digits 10 (reverseAdd n)).length)
    (hnot : ¬ ValidOverflowPrefix4
      (front (digits 10 (reverseAdd n)) 0)
      (front (digits 10 (reverseAdd n)) 1)
      (front (digits 10 (reverseAdd n)) 2)
      (front (digits 10 (reverseAdd n)) 3)) :
    Free (pairs (digits 10 n)) := by
  rcases (decimal_palindrome_criterion n hn).mp hpal with hf | hsp
  · exact hf
  · exact False.elim (hnot (overflow_palindrome_prefix4 n hn hsp hlen))

/-- Theorem 3.1 (Predecessor Structure of Overflow Palindromes):
    If `reverseAdd (reverseAdd x)` is an overflow palindrome (i.e. `Special (pairs (digits 10 (reverseAdd x)))`),
    then the preceding step `x → reverseAdd x` MUST be non-overflowing, every digit of `reverseAdd x`
    belongs to `{0, 5, 6}` (with units digit 5 and leading digit 6), and every pair sum of `x`
    belongs to `{0, 5, 9, 10, 15}` (with `p_0(x) = 5`). -/
theorem special_predecessor_structure (x : Nat) (hx : 0 < x)
    (hsp : Special (pairs (digits 10 (reverseAdd x)))) :
    let y := digits 10 (reverseAdd x)
    let px := pairs (digits 10 x)
    y.length = (digits 10 x).length ∧
    digit y 0 = 5 ∧
    digit y (y.length - 1) = 6 ∧
    (∀ i < y.length, digit y i = 0 ∨ digit y i = 5 ∨ digit y i = 6) ∧
    digit px 0 = 5 ∧
    (∀ i < px.length, digit px i = 0 ∨ digit px i = 5 ∨ digit px i = 9 ∨
      digit px i = 10 ∨ digit px i = 15) := by
  obtain ⟨⟨r⟩, good, sym, pos⟩ := real_run x hx
  have hy_pos : 0 < reverseAdd x := by unfold reverseAdd; omega
  obtain ⟨_, goodY, symY, posY⟩ := real_run (reverseAdd x) hy_pos
  have hs := r.size
  have hplen : (pairs (digits 10 x)).length = (digits 10 x).length := pairs_length _
  have hylen : (pairs (digits 10 (reverseAdd x))).length = (digits 10 (reverseAdd x)).length := pairs_length _
  -- Outer pair sum of y must be 11 because y is valid (leading digit > 0) and Special
  have hy_lead_pos : 0 < digit (digits 10 (reverseAdd x)) ((digits 10 (reverseAdd x)).length - 1) :=
    (r.valid ((digits 10 (reverseAdd x)).length - 1) (by omega)).2 (by omega)
  have hpy0_sp := hsp 0 (by omega)
  have hpy0_eq := pair_at (digits 10 (reverseAdd x)) 0 (by omega)
  rw [Nat.sub_zero] at hpy0_eq
  have hpy0 : digit (digits 10 (reverseAdd x)) 0 +
      digit (digits 10 (reverseAdd x)) ((digits 10 (reverseAdd x)).length - 1) = 11 := by
    omega
  -- If r had overflow (r.c px.length = 1), then leading digit of y is 1, forcing y_0 = 10, impossible!
  have hno_ov : r.c (pairs (digits 10 x)).length = 0 := by
    by_cases hc : r.c (pairs (digits 10 x)).length = 0
    · exact hc
    · have hc1 : r.c (pairs (digits 10 x)).length = 1 := by
        have := r.bit (pairs (digits 10 x)).length; omega
      have hlast := r.last
      rw [show (digits 10 (reverseAdd x)).length - 1 = (pairs (digits 10 x)).length by omega] at hpy0
      have hy0_lt := (r.valid 0 (by omega)).1
      omega
  have hlen_eq : (digits 10 (reverseAdd x)).length = (digits 10 x).length := by omega
  -- Now for every i < px.length, y_i = (px_i + c_i) % 10 and y_{L-1-i} = (px_i + c_{L-1-i}) % 10
  have hcol_all : ∀ i < (pairs (digits 10 x)).length,
      (digit (digits 10 (reverseAdd x)) i = 0 ∨
       digit (digits 10 (reverseAdd x)) i = 5 ∨
       digit (digits 10 (reverseAdd x)) i = 6) ∧
      (digit (pairs (digits 10 x)) i = 0 ∨
       digit (pairs (digits 10 x)) i = 5 ∨
       digit (pairs (digits 10 x)) i = 9 ∨
       digit (pairs (digits 10 x)) i = 10 ∨
       digit (pairs (digits 10 x)) i = 15) := by
    intro i hi
    have h1 := r.col i hi
    have h2 := r.col ((pairs (digits 10 x)).length - 1 - i) (by omega)
    rw [← sym i hi] at h2
    have hpi_sp := hsp i (by omega)
    rw [pair_at (digits 10 (reverseAdd x)) i (by omega),
        show (digits 10 (reverseAdd x)).length = (pairs (digits 10 x)).length by omega] at hpi_sp
    have hb1 := r.bit i
    have hb2 := r.bit (i + 1)
    have hb3 := r.bit ((pairs (digits 10 x)).length - 1 - i)
    have hb4 := r.bit ((pairs (digits 10 x)).length - 1 - i + 1)
    have hd1 := r.bound i hi
    have hd2 := r.bound ((pairs (digits 10 x)).length - 1 - i) (by omega)
    have hgood := (good i hi).1
    omega
  -- At i = 0, c_0 = 0 and c_L = 0, and y_0 + y_{L-1} = 11 forces y_0 = 5, y_{L-1} = 6, px_0 = 5
  have h0_lo := r.col 0 pos
  rw [r.init, Nat.zero_add] at h0_lo
  have h0_hi := r.col ((pairs (digits 10 x)).length - 1) (by omega)
  have h0_sym := sym 0 pos
  rw [Nat.sub_zero] at h0_sym
  rw [← h0_sym, Nat.sub_add_cancel pos, hno_ov] at h0_hi
  rw [show (digits 10 (reverseAdd x)).length = (pairs (digits 10 x)).length by omega] at hpy0
  have hb1 := r.bit 1
  have hbL1 := r.bit ((pairs (digits 10 x)).length - 1)
  have hd0 := r.bound 0 pos
  have hdL := r.bound ((pairs (digits 10 x)).length - 1) (by omega)
  have hgood0 := (good 0 pos).1
  refine ⟨hlen_eq, by omega, ?_, ?_, by omega, ?_⟩
  · rw [show (digits 10 (reverseAdd x)).length = (pairs (digits 10 x)).length by omega]
    omega
  · intro i hi
    exact (hcol_all i (by omega)).1
  · intro i hi
    exact (hcol_all i hi).2

/-- The strong witness digit-sum set `W = {6, 7, 8, 16, 17, 18}`:
    for every `p ∈ W` and every carry `c ∈ {0, 1}`, `(p + c) % 10 ≥ 6`. -/
def InStrongW (p : Nat) : Prop :=
  p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 16 ∨ p = 17 ∨ p = 18

/-- Theorem 3.3 (Unconditional Two-Column Strong Witness Theorem):
    If any positive integer `n` has two adjacent mirrored pair sums `p_i, p_{i+1} ∈ {6, 7, 8, 16, 17, 18}`,
    then `reverseAdd (reverseAdd n)` is NEVER a palindrome (for all widths, both overflow and
    non-overflow first steps, and all interior/boundary carries). -/
theorem strong_two_column_witness (n i : Nat) (hn : 0 < n)
    (hi : i + 1 < (digits 10 n).length)
    (h0 : InStrongW (digit (pairs (digits 10 n)) i))
    (h1 : InStrongW (digit (pairs (digits 10 n)) (i + 1))) :
    ¬ IsPalindrome 10 (reverseAdd (reverseAdd n)) := by
  intro hpal
  have hy_pos : 0 < reverseAdd n := by unfold reverseAdd; omega
  obtain ⟨⟨r⟩, good, sym, pos⟩ := real_run n hn
  have hs := r.size
  have hplen : (pairs (digits 10 n)).length = (digits 10 n).length := pairs_length _
  have h_lo_i := r.col i (by omega)
  have h_lo_i1 := r.col (i + 1) (by omega)
  have h_hi_i := r.col ((pairs (digits 10 n)).length - 1 - i) (by omega)
  rw [← sym i (by omega)] at h_hi_i
  have hbi := r.bit i
  have hbi1 := r.bit (i + 1)
  have hbi2 := r.bit (i + 1 + 1)
  have hbh := r.bit ((pairs (digits 10 n)).length - 1 - i)
  have hbh1 := r.bit ((pairs (digits 10 n)).length - 1 - i + 1)
  have hdi := r.bound i (by omega)
  have hdi1 := r.bound (i + 1) (by omega)
  have hdh := r.bound ((pairs (digits 10 n)).length - 1 - i) (by omega)
  -- Since p_i, p_{i+1} ∈ {6,7,8,16,17,18}, all three output digits y_i, y_{i+1}, y_{L-1-i} are ≥ 6!
  have hy_i_ge : 6 ≤ digit (digits 10 (reverseAdd n)) i := by
    unfold InStrongW at h0; omega
  have hy_i1_ge : 6 ≤ digit (digits 10 (reverseAdd n)) (i + 1) := by
    unfold InStrongW at h1; omega
  have hy_hi_ge : 6 ≤ digit (digits 10 (reverseAdd n)) ((pairs (digits 10 n)).length - 1 - i) := by
    unfold InStrongW at h0; omega
  -- Case split on whether n → reverseAdd n overflows:
  rcases (show r.c (pairs (digits 10 n)).length = 0 ∨ r.c (pairs (digits 10 n)).length = 1
    by have := r.bit (pairs (digits 10 n)).length; omega) with hov0 | hov1
  · -- No overflow: p'_i = y_i + y_{L-1-i} ≥ 12! Kills BOTH Free (< 10) and Special ({0, 11})!
    have hp_next : 12 ≤ digit (pairs (digits 10 (reverseAdd n))) i := by
      rw [pair_at (digits 10 (reverseAdd n)) i (by omega),
          show (digits 10 (reverseAdd n)).length = (pairs (digits 10 n)).length by omega]
      omega
    rcases (decimal_palindrome_criterion (reverseAdd n) hy_pos).mp hpal with hf | hsp
    · have := hf i (by rw [pairs_length]; omega); omega
    · have := hsp i (by rw [pairs_length]; omega); omega
  · -- Overflow: p'_{i+1} = y_{i+1} + y_{L-1-i} ≥ 12! Kills BOTH Free and Special!
    have hp_next : 12 ≤ digit (pairs (digits 10 (reverseAdd n))) (i + 1) := by
      rw [pair_at (digits 10 (reverseAdd n)) (i + 1) (by omega),
          show (digits 10 (reverseAdd n)).length - 1 - (i + 1) =
            (pairs (digits 10 n)).length - 1 - i by omega]
      omega
    rcases (decimal_palindrome_criterion (reverseAdd n) hy_pos).mp hpal with hf | hsp
    · have := hf (i + 1) (by rw [pairs_length]; omega); omega
    · have := hsp (i + 1) (by rw [pairs_length]; omega); omega

/-- Exact contiguous block transition law with both boundary carries `a = c_i`, `b = c_{L-i-w}`,
    and global overflow bit `g = c_L`. -/
def blockSlice (p : List Nat) (i w : Nat) : List Nat :=
  (List.range w).map (fun r => digit p (i + r))

def scanCarry (f : Nat → Nat) (s : Nat) : Nat → Nat
  | 0 => s
  | r + 1 => (f r + scanCarry f s r) / 10

def blockLoCarry (B : List Nat) (a : Nat) := scanCarry (digit B) a
def blockHiCarry (B : List Nat) (b : Nat) := scanCarry (fun r => digit B (B.length - 1 - r)) b

def blockNext (B : List Nat) (a b g : Nat) : List Nat :=
  let yLo := fun r => (digit B r + blockLoCarry B a r) % 10
  let yHi := fun r => (digit B r + blockHiCarry B b (B.length - 1 - r)) % 10
  if g = 0 then
    (List.range B.length).map (fun r => yLo r + yHi r)
  else
    (List.range (B.length - 1)).map (fun r => yLo (r + 1) + yHi r)

/-- Theorem 3.4 (Exact Contiguous Block Transition Law):
    For every positive integer `n`, every contiguous interior block `B = (p_i, ..., p_{i+w-1})`
    with `i + w ≤ L`, the exact next block in `pairs (digits 10 (reverseAdd n))` is completely
    determined by `B`, low incoming carry `a = c_i`, high incoming carry `b = c_{L-i-w}`,
    and global overflow bit `g = c_L`. -/
theorem block_transition_law (n i w : Nat) (hn : 0 < n) (hw : i + w ≤ (digits 10 n).length) :
    ∃ r : Run (pairs (digits 10 n)) (digits 10 (reverseAdd n)) 0,
      let L := (digits 10 n).length
      let B := blockSlice (pairs (digits 10 n)) i w
      let a := r.c i
      let b := r.c (L - i - w)
      let g := r.c L
      (g = 0 → blockSlice (pairs (digits 10 (reverseAdd n))) i w = blockNext B a b 0) ∧
      (g = 1 → 0 < w →
        blockSlice (pairs (digits 10 (reverseAdd n))) (i + 1) (w - 1) = blockNext B a b 1) := by
  obtain ⟨⟨r⟩, _, sym, _⟩ := real_run n hn
  refine ⟨r, ?_⟩
  have hplen : (pairs (digits 10 n)).length = (digits 10 n).length := pairs_length _
  have hs := r.size
  have hBlen : (blockSlice (pairs (digits 10 n)) i w).length = w := by simp [blockSlice]
  have hBdig : ∀ r0 < w, digit (blockSlice (pairs (digits 10 n)) i w) r0 =
      digit (pairs (digits 10 n)) (i + r0) := by
    intro r0 hr0
    rw [get _ _ (by simp [blockSlice]; omega)]
    simp [blockSlice]
  have hcol : ∀ idx < (digits 10 n).length,
      r.c (idx + 1) = (digit (pairs (digits 10 n)) idx + r.c idx) / 10 ∧
      digit (digits 10 (reverseAdd n)) idx = (digit (pairs (digits 10 n)) idx + r.c idx) % 10 := by
    intro idx hidx
    have hc := r.col idx (by omega)
    have hbd := r.bound idx (by omega)
    constructor <;> omega
  have hlo : ∀ t ≤ w, blockLoCarry (blockSlice (pairs (digits 10 n)) i w) (r.c i) t = r.c (i + t) := by
    intro t
    induction t with
    | zero => intro _; simp [blockLoCarry, scanCarry]
    | succ t ih =>
      intro ht
      change (digit (blockSlice (pairs (digits 10 n)) i w) t +
        blockLoCarry (blockSlice (pairs (digits 10 n)) i w) (r.c i) t) / 10 = r.c (i + (t + 1))
      rw [hBdig t (by omega), ih (by omega), show i + (t + 1) = (i + t) + 1 by omega]
      exact (hcol (i + t) (by omega)).1.symm
  have hhi : ∀ t ≤ w,
      blockHiCarry (blockSlice (pairs (digits 10 n)) i w) (r.c ((digits 10 n).length - i - w)) t =
        r.c ((digits 10 n).length - i - w + t) := by
    intro t
    induction t with
    | zero => intro _; simp [blockHiCarry, scanCarry]
    | succ t ih =>
      intro ht
      change (digit (blockSlice (pairs (digits 10 n)) i w)
          ((blockSlice (pairs (digits 10 n)) i w).length - 1 - t) +
        blockHiCarry (blockSlice (pairs (digits 10 n)) i w)
          (r.c ((digits 10 n).length - i - w)) t) / 10 =
        r.c ((digits 10 n).length - i - w + (t + 1))
      rw [hBlen, hBdig (w - 1 - t) (by omega), ih (by omega)]
      have hsym := sym (i + (w - 1 - t)) (by omega)
      rw [hplen, show (digits 10 n).length - 1 - (i + (w - 1 - t)) =
          (digits 10 n).length - i - w + t by omega] at hsym
      rw [hsym, show (digits 10 n).length - i - w + (t + 1) =
          ((digits 10 n).length - i - w + t) + 1 by omega]
      exact (hcol ((digits 10 n).length - i - w + t) (by omega)).1.symm
  have hyLo : ∀ r0 < w,
      (digit (blockSlice (pairs (digits 10 n)) i w) r0 +
        blockLoCarry (blockSlice (pairs (digits 10 n)) i w) (r.c i) r0) % 10 =
      digit (digits 10 (reverseAdd n)) (i + r0) := by
    intro r0 hr0
    rw [hBdig r0 hr0, hlo r0 (by omega)]
    exact (hcol (i + r0) (by omega)).2.symm
  have hyHi : ∀ r0 < w,
      (digit (blockSlice (pairs (digits 10 n)) i w) r0 +
        blockHiCarry (blockSlice (pairs (digits 10 n)) i w)
          (r.c ((digits 10 n).length - i - w))
          ((blockSlice (pairs (digits 10 n)) i w).length - 1 - r0)) % 10 =
      digit (digits 10 (reverseAdd n)) ((digits 10 n).length - 1 - (i + r0)) := by
    intro r0 hr0
    rw [hBlen, hBdig r0 hr0, hhi (w - 1 - r0) (by omega)]
    have hidx : (digits 10 n).length - i - w + (w - 1 - r0) =
        (digits 10 n).length - 1 - (i + r0) := by omega
    rw [hidx]
    have hsym := sym (i + r0) (by omega)
    rw [hplen] at hsym
    rw [hsym]
    exact (hcol ((digits 10 n).length - 1 - (i + r0)) (by omega)).2.symm
  constructor
  · intro hg0
    unfold blockSlice blockNext
    rw [hBlen]
    simp only [↓reduceIte]
    apply List.map_congr_left
    intro r0 hr0
    have hr0' := List.mem_range.mp hr0
    rw [hyLo r0 hr0', hyHi r0 hr0', pair_at (digits 10 (reverseAdd n)) (i + r0) (by omega),
        show (digits 10 (reverseAdd n)).length = (digits 10 n).length by omega]
  · intro hg1 hwpos
    unfold blockSlice blockNext
    rw [hBlen]
    simp only [Nat.one_ne_zero, ↓reduceIte]
    apply List.map_congr_left
    intro r0 hr0
    have hr0' := List.mem_range.mp hr0
    have h1 := hyLo (r0 + 1) (by omega)
    have h2 := hyHi r0 (by omega)
    rw [h1, h2, pair_at (digits 10 (reverseAdd n)) (i + 1 + r0) (by omega),
        show i + (r0 + 1) = i + 1 + r0 by omega,
        show (digits 10 (reverseAdd n)).length - 1 - (i + 1 + r0) =
          (digits 10 n).length - 1 - (i + r0) by omega]

#print axioms overflow_palindrome_prefix4
#print axioms carry_free_of_non_overflow_prefix4
#print axioms special_predecessor_structure
#print axioms strong_two_column_witness
#print axioms block_transition_law

end Continuum.Research.Line3
