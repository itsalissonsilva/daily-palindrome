import Continuum.GrowthCode

/-!
# Exponential Zero-Density of Reachable Carry-Free Rows `F`

Proves, with zero `sorry` and strictly standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), that across ALL positive integers `n > 0` and ALL widths `W`:

1. **Growth into `F` (`decimal_growth_F_prefix_bound`)**:
   Every length-`m` prefix of `row (reverseAdd n)` for a carry-free growth step
   is accepted by the exact 10-state alternating-quotient DFA `gStep`, whose accepted
   language of length `m` over `{0..9}` satisfies
     `1000 ^ m * countDfa 10 gStep gAcc 0 m ≤ 6709 * 6691 ^ m`
   (matching the exact Perron-Frobenius spectral radius `1 / (2 sin(π/42)) ≈ 6.69074500`).

2. **Stay into `F` (`decimal_stay_F_prefix_bound`)**:
   Every length-`m` prefix of `row (reverseAdd n)` for a carry-free stay step
   is accepted by the exact 15-state subset-DFA `sStepC` of the 4-state carry automaton,
   whose accepted language of length `m` over `{0..9}` satisfies
     `10000 ^ m * countDfa 10 sStepC sAcc 1 m ≤ 106892 * 99373 ^ m`
   (matching the exact spectral radius `λ_S(F) ≈ 9.93720751 < 10`, even with `9`s allowed!).

3. **Stay into `F_{≤ 8}` (`decimal_stay_F8_prefix_bound`)**:
   Restricted to `9`-free carry-free rows `{0..8}^*`, the same Stay DFA satisfies
     `10000 ^ m * countDfa 9 sStepC sAcc 1 m ≤ 11297 * 87512 ^ m`
   (matching the exact spectral radius `λ_S(F_{≤8}) ≈ 8.75112023 < 9`).

4. **Universal Depth-≥ 1 Zero-Density for ALL of `F` (`decimal_depth1_F_zero_density`)**:
   Combining Growth and Stay, EVERY length-`m` prefix of ANY carry-free `reverseAdd n`
   (`n > 0`, any width `W ≥ m`, either parity, including rows containing `9`s) satisfies
   `isDepth1F w = true`, and
     `10000 ^ m * ((allWords 10 m).filter isDepth1F).length ≤ 113601 * 99373 ^ m`,
   proving that asymptotically 100% of all `10 ^ m` carry-free prefixes in `F` are
   depth-0 Garden-of-Eden (unreachable in ≥ 1 step from any `n > 0`).
-/

namespace Continuum
open RA FoldInverse EnergySearch GrowthCode

namespace FZeroDensity

/-- Exact list of all length-`m` words over `{0, ..., alpha - 1}`. -/
def allWords (alpha : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | m + 1 => (List.range alpha).flatMap fun q => (allWords alpha m).map (q :: ·)

/-- Run a deterministic finite automaton on a word. -/
def runDfa (step : Nat → Nat → Nat) : Nat → List Nat → Nat
  | s, [] => s
  | s, q :: rest => runDfa step (step s q) rest

/-- Exact count of words in `allWords alpha m` accepted from state `s`. -/
def countDfa (alpha : Nat) (step : Nat → Nat → Nat) (acc : Nat → Bool) (s m : Nat) : Nat :=
  ((allWords alpha m).filter (fun w => acc (runDfa step s w))).length

/-- First `m` entries of `xs`, using `RA.digit`. -/
def prefixList (xs : List Nat) (m : Nat) : List Nat :=
  (List.range m).map (fun i => digit xs i)

/-! ## Generic List & Perron-Frobenius Counting Lemmas -/

private theorem filter_append {α : Type} (p : α → Bool) (xs ys : List α) :
    (xs ++ ys).filter p = xs.filter p ++ ys.filter p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, List.filter]
    cases p x <;> simp [ih]

private theorem length_filter_flatMap {α β : Type} (p : β → Bool) (f : α → List β) (xs : List α) :
    ((xs.flatMap f).filter p).length = (xs.map fun x => ((f x).filter p).length).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons, filter_append, List.length_append, ih]

private theorem length_filter_map {α β : Type} (p : β → Bool) (f : α → β) (xs : List α) :
    ((xs.map f).filter p).length = (xs.filter (fun x => p (f x))).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.filter]
    cases p (f x) <;> simp [ih]

private theorem length_filter_or {α : Type} (p q : α → Bool) (xs : List α) :
    (xs.filter (fun x => p x || q x)).length ≤ (xs.filter p).length + (xs.filter q).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter]
    cases p x <;> cases q x <;> simp <;> omega

private theorem sum_mul_left (c : Nat) (xs : List Nat) :
    c * xs.sum = (xs.map (c * ·)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons, List.map_cons, Nat.mul_add, ih]

private theorem sum_mul_right (xs : List Nat) (c : Nat) :
    xs.sum * c = (xs.map (· * c)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons, List.map_cons, Nat.add_mul, ih]

private theorem sum_le_sum {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hx := h x (by simp)
    have hrest := ih (fun y hy => h y (by simp [hy]))
    omega

private theorem sum_eq_zero {α : Type} (xs : List α) (f : α → Nat)
    (h : ∀ x ∈ xs, f x = 0) :
    (xs.map f).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, h x (by simp), Nat.zero_add]
    exact ih (fun y hy => h y (by simp [hy]))

theorem length_allWords (alpha m : Nat) :
    (allWords alpha m).length = alpha ^ m := by
  induction m with
  | zero => simp [allWords]
  | succ m ih =>
    have hlen : ∀ (xs : List Nat),
        (xs.flatMap fun q => (allWords alpha m).map (q :: ·)).length = xs.length * alpha ^ m := by
      intro xs
      induction xs with
      | nil => simp
      | cons x xs ihx =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, ih, ihx, List.length_cons]
        rw [Nat.succ_mul, Nat.add_comm]
    simp only [allWords, hlen, List.length_range, Nat.pow_succ, Nat.mul_comm]

theorem mem_allWords (alpha m : Nat) (w : List Nat) :
    w ∈ allWords alpha m ↔ w.length = m ∧ ∀ d ∈ w, d < alpha := by
  induction m generalizing w with
  | zero =>
    simp only [allWords, List.mem_singleton]
    constructor
    · intro h; subst h; simp
    · rintro ⟨hl, _⟩; cases w with | nil => rfl | cons _ _ => simp at hl
  | succ m ih =>
    simp only [allWords, List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨q, hq, tail, htail, rfl⟩
      have ⟨htlen, htd⟩ := (ih tail).mp htail
      refine ⟨by simp [htlen], fun d hd => ?_⟩
      simp only [List.mem_cons] at hd
      rcases hd with rfl | hdt
      · exact hq
      · exact htd d hdt
    · rintro ⟨hl, hd⟩
      cases w with
      | nil => simp at hl
      | cons q tail =>
        refine ⟨q, hd q (by simp), tail, (ih tail).mpr ⟨by simp at hl; exact hl, fun d hdt => hd d (by simp [hdt])⟩, rfl⟩

theorem runDfa_append (step : Nat → Nat → Nat) (s : Nat) (xs ys : List Nat) :
    runDfa step s (xs ++ ys) = runDfa step (runDfa step s xs) ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons q xs ih => simp only [List.cons_append, runDfa, ih]

theorem prefixList_succ (xs : List Nat) (m : Nat) :
    prefixList xs (m + 1) = prefixList xs m ++ [digit xs m] := by
  simp [prefixList, List.range_succ]

theorem prefixList_mem_allWords (xs : List Nat) (alpha m : Nat)
    (h : ∀ i < m, digit xs i < alpha) :
    prefixList xs m ∈ allWords alpha m := by
  rw [mem_allWords]
  refine ⟨by simp [prefixList], fun d hd => ?_⟩
  simp only [prefixList, List.mem_map, List.mem_range] at hd
  rcases hd with ⟨i, hi, rfl⟩
  exact h i hi

private theorem countDfa_succ (alpha : Nat) (step : Nat → Nat → Nat) (acc : Nat → Bool) (s m : Nat) :
    countDfa alpha step acc s (m + 1) =
      ((List.range alpha).map fun q => countDfa alpha step acc (step s q) m).sum := by
  change (((List.range alpha).flatMap fun q => (allWords alpha m).map (q :: ·)).filter
      (fun w => acc (runDfa step s w))).length = _
  rw [length_filter_flatMap]
  congr 1
  apply List.map_congr_left
  intro q _
  rw [length_filter_map]
  rfl

/-- Generic Perron-Frobenius upper bound for any finite automaton. -/
theorem dfa_perron_bound (alpha num den : Nat) (step : Nat → Nat → Nat) (acc : Nat → Bool)
    (wt : Nat → Nat)
    (h0 : ∀ s, (if acc s then 1 else 0) ≤ wt s)
    (hstep : ∀ s, den * ((List.range alpha).map fun q => wt (step s q)).sum ≤ num * wt s) :
    ∀ m s, den ^ m * countDfa alpha step acc s m ≤ wt s * num ^ m := by
  intro m
  induction m with
  | zero =>
    intro s
    have hc0 : countDfa alpha step acc s 0 = if acc s then 1 else 0 := by
      unfold countDfa allWords
      simp only [List.filter, runDfa]
      cases acc s <;> rfl
    rw [hc0, Nat.pow_zero, Nat.pow_zero, Nat.one_mul, Nat.mul_one]
    exact h0 s
  | succ m ih =>
    intro s
    rw [countDfa_succ, Nat.pow_succ, Nat.mul_comm (den ^ m) den, Nat.mul_assoc,
      sum_mul_left (den ^ m), List.map_map]
    have h1 : ((List.range alpha).map fun q => den ^ m * countDfa alpha step acc (step s q) m).sum ≤
        ((List.range alpha).map fun q => wt (step s q) * num ^ m).sum :=
      sum_le_sum (List.range alpha)
        (fun q => den ^ m * countDfa alpha step acc (step s q) m)
        (fun q => wt (step s q) * num ^ m)
        (fun q _ => ih (step s q))
    have h2 : ((List.range alpha).map fun q => wt (step s q) * num ^ m).sum =
        ((List.range alpha).map fun q => wt (step s q)).sum * num ^ m := by
      rw [sum_mul_right, List.map_map]
      rfl
    have h3 : den * ((List.range alpha).map fun q => den ^ m * countDfa alpha step acc (step s q) m).sum ≤
        den * ((List.range alpha).map fun q => wt (step s q) * num ^ m).sum :=
      Nat.mul_le_mul_left den h1
    have h4 : den * (((List.range alpha).map fun q => wt (step s q)).sum * num ^ m) =
        (den * ((List.range alpha).map fun q => wt (step s q)).sum) * num ^ m := by
      rw [Nat.mul_assoc]
    have h5 : (den * ((List.range alpha).map fun q => wt (step s q)).sum) * num ^ m ≤
        (num * wt s) * num ^ m :=
      Nat.mul_le_mul_right (num ^ m) (hstep s)
    have h6 : (num * wt s) * num ^ m = wt s * num ^ (m + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm (num ^ m) num, Nat.mul_comm num (wt s), Nat.mul_assoc]
    change den * ((List.range alpha).map fun q => den ^ m * countDfa alpha step acc (step s q) m).sum ≤
      wt s * num ^ (m + 1)
    rw [h2, h4] at h3
    omega

/-! ## Part 1: Exact 10-State Growth-into-`F` DFA & Perron Bound (`6691 / 1000`) -/

def gStep (s q : Nat) : Nat :=
  if s ≤ 9 ∧ s ≤ q ∧ q ≤ 9 then q - s else 10

def gAcc (s : Nat) : Bool := decide (s ≤ 9)

def wG : Nat → Nat
  | 0 => 6709
  | 1 => 6559
  | 2 => 6263
  | 3 => 5827
  | 4 => 5260
  | 5 => 4576
  | 6 => 3790
  | 7 => 2919
  | 8 => 1983
  | 9 => 1003
  | _ => 0

private theorem wG_h0_fin : ∀ s < 11, (if gAcc s then 1 else 0) ≤ wG s := by decide

private theorem wG_h0 (s : Nat) : (if gAcc s then 1 else 0) ≤ wG s := by
  by_cases hs : s < 11
  · exact wG_h0_fin s hs
  · have : gAcc s = false := by unfold gAcc; simp; omega
    rw [this]; exact Nat.zero_le _

private theorem wG_step_fin :
    ∀ s < 11, 1000 * ((List.range 10).map fun q => wG (gStep s q)).sum ≤ 6691 * wG s := by
  decide

private theorem wG_step (s : Nat) :
    1000 * ((List.range 10).map fun q => wG (gStep s q)).sum ≤ 6691 * wG s := by
  by_cases hs : s < 11
  · exact wG_step_fin s hs
  · have hsum : ((List.range 10).map fun q => wG (gStep s q)).sum = 0 :=
      sum_eq_zero (List.range 10) (fun q => wG (gStep s q)) (fun q _ => by
        unfold gStep; rw [ite_eq_right (by omega)]; rfl)
    rw [hsum]; simp

theorem growth_F_sound (n : Nat) (hn : 0 < n)
    (g : width n < width (reverseAdd n)) (free : Free (row (reverseAdd n))) :
    ∀ m ≤ width (reverseAdd n),
      gAcc (runDfa gStep 0 (prefixList (row (reverseAdd n)) m)) = true := by
  obtain ⟨z, hz0, _, hlink⟩ := decimal_free_growth n hn g free
  have hw : width (reverseAdd n) = width n + 1 := by
    obtain ⟨⟨r⟩, _, _, _⟩ := real_run n hn
    unfold width at *
    rw [← pairs_length (digits 10 n)] at *
    have := r.size
    have := r.bit (pairs (digits 10 n)).length
    omega
  have hrun : ∀ m ≤ width (reverseAdd n),
      runDfa gStep 0 (prefixList (row (reverseAdd n)) m) = z m ∧ z m ≤ 9 := by
    intro m
    induction m with
    | zero =>
      intro _
      simp [prefixList, runDfa, hz0]
    | succ m ih =>
      intro hm
      have ⟨hrm, hzm⟩ := ih (by omega)
      rw [prefixList_succ, runDfa_append, hrm]
      have hq_lt : digit (row (reverseAdd n)) m < 10 := by
        apply free m
        unfold row width at *
        rw [pairs_length]
        omega
      have hlm := hlink m (by omega)
      have hznext : z (m + 1) ≤ 9 := by omega
      have hst : gStep (z m) (digit (row (reverseAdd n)) m) = z (m + 1) := by
        unfold gStep
        rw [ite_eq_left (by omega)]
        omega
      simp only [runDfa, hst]
      exact ⟨trivial, hznext⟩
  intro m hm
  have ⟨hrm, hzm⟩ := hrun m hm
  rw [hrm]
  unfold gAcc
  simp [hzm]

/-- Exact Growth-into-`F` exponential counting bound (`6691 / 1000 ≈ 6.691` vs exact `6.690745`). -/
theorem decimal_growth_F_prefix_bound (m : Nat) :
    1000 ^ m * countDfa 10 gStep gAcc 0 m ≤ 6709 * 6691 ^ m :=
  dfa_perron_bound 10 6691 1000 gStep gAcc wG wG_h0 wG_step m 0

/-! ## Part 2: Exact 15-State Stay-into-`F` Subset-DFA & Perron Bounds (`99373 / 10000`, `87512 / 10000`) -/

def bitSet (mask idx : Nat) : Bool := decide ((mask / 2 ^ idx) % 2 = 1)

/-- Exact 4-state Stay-into-`F` NFA transition mask (`st = 2*a + b`, `q ∈ 0..9`). -/
def sNfa (st q : Nat) : Nat :=
  match st with
  | 0 => if q % 2 = 0 then 1 else 2
  | 1 => if q = 9 then 10 else if q % 2 = 0 then 4 else 8
  | 2 => if q = 0 then 0 else if q = 9 then 5 else if q % 2 = 0 then 2 else 1
  | 3 => if q % 2 = 0 then 8 else 4
  | _ => 0

/-- Exact 15-state Stay-into-`F` subset-DFA transition (`mask ∈ 0..15`). -/
def sStep (mask q : Nat) : Nat :=
  (if bitSet mask 0 then sNfa 0 q else 0) |||
  (if bitSet mask 1 then sNfa 1 q else 0) |||
  (if bitSet mask 2 then sNfa 2 q else 0) |||
  (if bitSet mask 3 then sNfa 3 q else 0)

/-- Gated `sStep` returning `0` for `mask ≥ 16`. -/
def sStepC (mask q : Nat) : Nat :=
  if mask < 16 then sStep mask q else 0

def sAcc (mask : Nat) : Bool := decide (0 < mask ∧ mask < 16)

def wS : Nat → Nat
  | 1 => 106892
  | 2 => 105550
  | 3 => 144777
  | 4 => 100000
  | 5 => 143955
  | 6 => 146215
  | 7 => 165403
  | 8 => 101272
  | 9 => 148075
  | 10 => 143780
  | 11 => 165567
  | 12 => 140499
  | 13 => 164771
  | 14 => 164285
  | 15 => 175810
  | _ => 0

def wS8 : Nat → Nat
  | 1 => 11297
  | 2 => 10594
  | 3 => 21889
  | 4 => 10006
  | 5 => 21301
  | 6 => 20594
  | 7 => 31890
  | 8 => 10670
  | 9 => 21960
  | 10 => 21262
  | 11 => 32553
  | 12 => 20674
  | 13 => 31965
  | 14 => 31263
  | 15 => 42552
  | _ => 0

private theorem sStep_lt_16_fin :
    ∀ m ∈ List.range 16, ∀ q ∈ List.range 10, sStep m q < 16 := by decide

private theorem sStep_bit_mono_fin :
    ∀ m ∈ List.range 16, ∀ st ∈ List.range 4, ∀ st' ∈ List.range 4, ∀ q ∈ List.range 10,
      bitSet m st = true → bitSet (sNfa st q) st' = true → bitSet (sStep m q) st' = true := by
  decide

private theorem bitSet_pos_fin :
    ∀ m ∈ List.range 16, ∀ st ∈ List.range 4, bitSet m st = true → 0 < m := by decide

private theorem sNfa_sound (a b f e p lo hi q : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1) (hf : f ≤ 1) (he : e ≤ 1)
    (hp : p ≤ 18) (hlo : lo < 10) (hhi : hi < 10) (hq : q < 10)
    (h1 : p + a = lo + 10 * f) (h2 : p + e = hi + 10 * b) (h3 : q = lo + hi) :
    bitSet (sNfa (2 * a + b) q) (2 * f + e) = true := by
  rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;>
  rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl <;>
  rcases (show f = 0 ∨ f = 1 by omega) with rfl | rfl <;>
  rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl <;>
  (simp only [Nat.reduceMul, Nat.reduceAdd, sNfa, bitSet]; repeat' first | split | simp <;> omega)

private theorem wS_h0_fin : ∀ m < 16, (if sAcc m then 1 else 0) ≤ wS m := by decide

private theorem wS_h0 (m : Nat) : (if sAcc m then 1 else 0) ≤ wS m := by
  by_cases hm : m < 16
  · exact wS_h0_fin m hm
  · have : sAcc m = false := by unfold sAcc; simp; omega
    rw [this]; exact Nat.zero_le _

private theorem wS_step_fin_c :
    ∀ m < 16, 10000 * ((List.range 10).map fun q => wS (sStepC m q)).sum ≤ 99373 * wS m := by
  decide

private theorem wS_step (m : Nat) :
    10000 * ((List.range 10).map fun q => wS (sStepC m q)).sum ≤ 99373 * wS m := by
  by_cases hm : m < 16
  · exact wS_step_fin_c m hm
  · have hsum : ((List.range 10).map fun q => wS (sStepC m q)).sum = 0 :=
      sum_eq_zero (List.range 10) (fun q => wS (sStepC m q)) (fun q _ => by
        unfold sStepC; rw [ite_eq_right hm]; rfl)
    rw [hsum]; simp

private theorem wS8_h0_fin : ∀ m < 16, (if sAcc m then 1 else 0) ≤ wS8 m := by decide

private theorem wS8_h0 (m : Nat) : (if sAcc m then 1 else 0) ≤ wS8 m := by
  by_cases hm : m < 16
  · exact wS8_h0_fin m hm
  · have : sAcc m = false := by unfold sAcc; simp; omega
    rw [this]; exact Nat.zero_le _

private theorem wS8_step_fin_c :
    ∀ m < 16, 10000 * ((List.range 9).map fun q => wS8 (sStepC m q)).sum ≤ 87512 * wS8 m := by
  decide

private theorem wS8_step (m : Nat) :
    10000 * ((List.range 9).map fun q => wS8 (sStepC m q)).sum ≤ 87512 * wS8 m := by
  by_cases hm : m < 16
  · exact wS8_step_fin_c m hm
  · have hsum : ((List.range 9).map fun q => wS8 (sStepC m q)).sum = 0 :=
      sum_eq_zero (List.range 9) (fun q => wS8 (sStepC m q)) (fun q _ => by
        unfold sStepC; rw [ite_eq_right hm]; rfl)
    rw [hsum]; simp

theorem stay_F_sound (n : Nat) (hn : 0 < n)
    (stay : width (reverseAdd n) = width n) (free : Free (row (reverseAdd n))) :
    ∀ m ≤ width (reverseAdd n),
      sAcc (runDfa sStepC 1 (prefixList (row (reverseAdd n)) m)) = true := by
  obtain ⟨⟨r⟩, good, sym, _⟩ := real_run n hn
  have hplen : (pairs (digits 10 n)).length = width n := pairs_length (digits 10 n)
  have hylen : (digits 10 (reverseAdd n)).length = width n := stay
  have hcend : r.c (pairs (digits 10 n)).length = 0 := by
    have := r.size
    have := r.bit (pairs (digits 10 n)).length
    omega
  have hinv : ∀ m ≤ width n,
      runDfa sStepC 1 (prefixList (row (reverseAdd n)) m) < 16 ∧
      bitSet (runDfa sStepC 1 (prefixList (row (reverseAdd n)) m))
        (2 * r.c m + r.c ((pairs (digits 10 n)).length - m)) = true := by
    intro m
    induction m with
    | zero =>
      intro _
      have hp0 : prefixList (row (reverseAdd n)) 0 = [] := rfl
      rw [hp0, Nat.sub_zero, r.init, hcend]
      decide
    | succ m ih =>
      intro hm
      have ⟨hmlt, hmbit⟩ := ih (by omega)
      rw [prefixList_succ, runDfa_append]
      have hq_lt : digit (row (reverseAdd n)) m < 10 := by
        apply free m
        unfold row
        rw [pairs_length]
        omega
      have hstep_eq : runDfa sStepC (runDfa sStepC 1 (prefixList (row (reverseAdd n)) m))
          [digit (row (reverseAdd n)) m] =
          sStep (runDfa sStepC 1 (prefixList (row (reverseAdd n)) m)) (digit (row (reverseAdd n)) m) := by
        simp only [runDfa, sStepC, ite_eq_left hmlt]
      rw [hstep_eq]
      refine ⟨sStep_lt_16_fin _ (List.mem_range.mpr hmlt) _ (List.mem_range.mpr hq_lt), ?_⟩
      have hm_lt : m < (pairs (digits 10 n)).length := by omega
      have hmir_lt : (pairs (digits 10 n)).length - 1 - m < (pairs (digits 10 n)).length := by omega
      have hcol_lo := r.col m hm_lt
      have hcol_hi := r.col ((pairs (digits 10 n)).length - 1 - m) hmir_lt
      rw [← sym m hm_lt, show (pairs (digits 10 n)).length - 1 - m + 1 = (pairs (digits 10 n)).length - m by omega] at hcol_hi
      have hp_le := (good m hm_lt).1
      have hlo_lt := r.bound m hm_lt
      have hhi_lt := r.bound ((pairs (digits 10 n)).length - 1 - m) hmir_lt
      have ha := r.bit m
      have hb := r.bit ((pairs (digits 10 n)).length - m)
      have hf := r.bit (m + 1)
      have he := r.bit ((pairs (digits 10 n)).length - 1 - m)
      have hq_eq : digit (row (reverseAdd n)) m =
          digit (digits 10 (reverseAdd n)) m + digit (digits 10 (reverseAdd n)) ((pairs (digits 10 n)).length - 1 - m) := by
        unfold row
        rw [pair_at _ _ (by omega), show (digits 10 (reverseAdd n)).length - 1 - m = (pairs (digits 10 n)).length - 1 - m by omega]
      have hnfa := sNfa_sound
        (r.c m) (r.c ((pairs (digits 10 n)).length - m))
        (r.c (m + 1)) (r.c ((pairs (digits 10 n)).length - 1 - m))
        (digit (pairs (digits 10 n)) m)
        (digit (digits 10 (reverseAdd n)) m)
        (digit (digits 10 (reverseAdd n)) ((pairs (digits 10 n)).length - 1 - m))
        (digit (row (reverseAdd n)) m)
        ha hb hf he hp_le hlo_lt hhi_lt hq_lt hcol_lo hcol_hi hq_eq
      rw [show (pairs (digits 10 n)).length - (m + 1) = (pairs (digits 10 n)).length - 1 - m by omega]
      exact sStep_bit_mono_fin
        _ (List.mem_range.mpr hmlt)
        _ (List.mem_range.mpr (by omega))
        _ (List.mem_range.mpr (by omega))
        _ (List.mem_range.mpr hq_lt)
        hmbit hnfa
  intro m hm
  have ⟨hlt, hbit⟩ := hinv m (by omega)
  have hst_lt : 2 * r.c m + r.c ((pairs (digits 10 n)).length - m) < 4 := by
    have := r.bit m; have := r.bit ((pairs (digits 10 n)).length - m); omega
  have hpos := bitSet_pos_fin _ (List.mem_range.mpr hlt) _ (List.mem_range.mpr hst_lt) hbit
  unfold sAcc
  simp [hpos, hlt]

/-- Exact Stay-into-`F` exponential counting bound (`99373 / 10000 ≈ 9.9373 < 10`). -/
theorem decimal_stay_F_prefix_bound (m : Nat) :
    10000 ^ m * countDfa 10 sStepC sAcc 1 m ≤ 106892 * 99373 ^ m :=
  dfa_perron_bound 10 99373 10000 sStepC sAcc wS wS_h0 wS_step m 1

/-- Exact Stay-into-`F_{≤ 8}` exponential counting bound (`87512 / 10000 ≈ 8.7512 < 9`). -/
theorem decimal_stay_F8_prefix_bound (m : Nat) :
    10000 ^ m * countDfa 9 sStepC sAcc 1 m ≤ 11297 * 87512 ^ m :=
  dfa_perron_bound 9 87512 10000 sStepC sAcc wS8 wS8_h0 wS8_step m 1

/-! ## Part 3: Combined Universal Depth-≥ 1 Zero-Density Theorem for ALL of `F` -/

def isDepth1F (w : List Nat) : Bool :=
  gAcc (runDfa gStep 0 w) || sAcc (runDfa sStepC 1 w)

/-- Every length-`m` prefix of ANY depth-≥ 1 carry-free row (`reverseAdd n ∈ F`, any `n > 0`)
    is accepted by `isDepth1F`. -/
theorem decimal_depth1_F_sound (n : Nat) (hn : 0 < n) (free : Free (row (reverseAdd n)))
    (m : Nat) (hm : m ≤ width (reverseAdd n)) :
    isDepth1F (prefixList (row (reverseAdd n)) m) = true := by
  have hstep : width (reverseAdd n) = width n ∨ width n < width (reverseAdd n) := by
    obtain ⟨⟨r⟩, _, _, _⟩ := real_run n hn
    unfold width
    rw [← pairs_length (digits 10 n)]
    have := r.size
    have := r.bit (pairs (digits 10 n)).length
    omega
  unfold isDepth1F
  rcases hstep with hstay | hgrow
  · rw [stay_F_sound n hn hstay free m hm]; simp
  · rw [growth_F_sound n hn hgrow free m hm]; simp

/-- Universal Depth-≥ 1 Zero-Density for ALL of `F = {0..9}^*`:
    Out of all `10 ^ m` carry-free prefixes of length `m`, the depth-≥ 1 reachable prefixes
    satisfy `10000 ^ m * count ≤ 113601 * 99373 ^ m` (`99373 / 100000 < 1` exponentially!). -/
theorem decimal_depth1_F_zero_density (m : Nat) :
    10000 ^ m * ((allWords 10 m).filter isDepth1F).length ≤ 113601 * 99373 ^ m := by
  have hsplit : ((allWords 10 m).filter isDepth1F).length ≤
      countDfa 10 gStep gAcc 0 m + countDfa 10 sStepC sAcc 1 m :=
    length_filter_or (fun w => gAcc (runDfa gStep 0 w)) (fun w => sAcc (runDfa sStepC 1 w)) (allWords 10 m)
  have hG := decimal_growth_F_prefix_bound m
  have hS := decimal_stay_F_prefix_bound m
  have h10 : 10000 ^ m = 10 ^ m * 1000 ^ m := by
    rw [← Nat.mul_pow]
  have hG10 : 10000 ^ m * countDfa 10 gStep gAcc 0 m ≤ 6709 * 66910 ^ m := by
    rw [h10, Nat.mul_assoc]
    have hm1 := Nat.mul_le_mul_left (10 ^ m) hG
    have hm2 : 10 ^ m * (6709 * 6691 ^ m) = 6709 * 66910 ^ m := by
      calc
        10 ^ m * (6709 * 6691 ^ m) = 6709 * (10 ^ m * 6691 ^ m) := by rw [Nat.mul_left_comm]
        _ = 6709 * (10 * 6691) ^ m := by rw [← Nat.mul_pow]
        _ = 6709 * 66910 ^ m := rfl
    rw [hm2] at hm1
    exact hm1
  have hpow : 66910 ^ m ≤ 99373 ^ m := Nat.pow_le_pow_left (by decide) m
  have hG2 : 6709 * 66910 ^ m ≤ 6709 * 99373 ^ m := Nat.mul_le_mul_left 6709 hpow
  have hmul : 10000 ^ m * ((allWords 10 m).filter isDepth1F).length ≤
      10000 ^ m * countDfa 10 gStep gAcc 0 m + 10000 ^ m * countDfa 10 sStepC sAcc 1 m := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left (10000 ^ m) hsplit
  omega

end FZeroDensity
end Continuum

#print axioms Continuum.FZeroDensity.growth_F_sound
#print axioms Continuum.FZeroDensity.decimal_growth_F_prefix_bound
#print axioms Continuum.FZeroDensity.stay_F_sound
#print axioms Continuum.FZeroDensity.decimal_stay_F_prefix_bound
#print axioms Continuum.FZeroDensity.decimal_stay_F8_prefix_bound
#print axioms Continuum.FZeroDensity.decimal_depth1_F_sound
#print axioms Continuum.FZeroDensity.decimal_depth1_F_zero_density
