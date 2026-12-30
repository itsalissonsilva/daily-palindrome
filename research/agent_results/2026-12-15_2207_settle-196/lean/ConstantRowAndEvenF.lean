import Continuum.EvenFlat

/-!
# Universal Even-F Stay Halving & All-Time Odd Constant-Row Exclusion

We prove three standalone, machine-checked theorems against `Continuum` (zero `sorry`, standard axioms):

1. **Universal Even-`F` Stay-Halving (`decimal_even_F_stay_halving` & `decimal_even_F_no_first_stay`):**
   For EVERY positive integer `x` of ANY width and EITHER parity, if `y = reverseAdd x` stays at the
   same width (`width y = width x`) and every mirror sum of `y` is even and `< 10` (`EvenFree (row y)`,
   an exponential slice of `F` of size `4 * 5^(⌊W/2⌋ - 1)`), then:
   - EVERY carry of `x + reverse x` is zero,
   - `digit (row x) i = digit (row y) i / 2` for every column `i < width x`,
   - and in particular `Free (row x)` ALREADY holds!
   Hence NO First-`F` orbit can EVER enter the exponential slice `F_even` via a Stay (`S`) step.

2. **Universal Odd-Width Constant-Row Exclusion (`decimal_odd_const_row_bound`):**
   For EVERY positive integer `n > 0`, EVERY `t ≥ 3`, and EVERY `r < 10`,
   `row (decimalOrbit n t)` is NEVER an odd-width constant row `(r, r, ..., r)` of width `≥ 3`.
   - Odd `r` fails center parity (`2 * d_c = r`).
   - Growth (`G`) into `(r, ..., r)` of odd width `2m+1` contradicts `Continuum.GrowthCode`
     (the alternating quotient `code r` satisfies `code r (m+1) = code r m`, forcing `r = 0`).
   - Stay (`S`) into `(r, ..., r)` halves to `(r/2, ..., r/2)` by Theorem 1, forcing strict descent
     `R_8 → R_4 → R_2 → ∅` (`R_2, R_6` unreachable at `t ≥ 1`; `R_4` at `t ≥ 2`; `R_8` at `t ≥ 3`).

3. **All-Time Exclusion on 196 (`decimal_196_avoids_odd_const_rows`):**
   For EVERY `t : Nat` and EVERY `r < 10`, `¬ OddConstRow r (decimalOrbit 196 t)`.
-/

namespace Continuum
open RA EnergySearch FoldInverse GrowthCode Strip

namespace FlatExclusions

/-- Every entry of the row is `< 10` and even (the exponential slice `F_even ⊆ F`). -/
def EvenFree (xs : List Nat) : Prop :=
  ∀ i, i < xs.length → digit xs i < 10 ∧ digit xs i % 2 = 0

/-- Odd-width constant row `(r, r, ..., r)` of width `≥ 3`. -/
def OddConstRow (r x : Nat) : Prop :=
  width x % 2 = 1 ∧ 3 ≤ width x ∧ ∀ i, i < width x → digit (row x) i = r

/-- Even-width constant row `(r, r, ..., r)` of width `≥ 2`. -/
def EvenConstRow (r x : Nat) : Prop :=
  width x % 2 = 0 ∧ 2 ≤ width x ∧ ∀ i, i < width x → digit (row x) i = r

/-- Even-width constant-quotient flat target `Q^(2)_{2m} = (2, 4, ..., 4, 2)` of width `≥ 2`. -/
def EvenQ2 (x : Nat) : Prop :=
  width x % 2 = 0 ∧ 2 ≤ width x ∧
  outer x = 2 ∧ ∀ i, 0 < i → i + 1 < width x → digit (row x) i = 4

/-- Helper: in any carry run with `c_L = 0` (Stay step) and `EvenFree (pairs y)`,
    every pair of symmetric carries `(c_k, c_{L-k})` vanishes and every pair sum halves! -/
private theorem stay_even_free_zero_carries {p y : List Nat} (r : Run p y 0)
    (_good : Good p) (sym : Sym p) (stay : r.c p.length = 0) (ef : EvenFree (pairs y)) :
    (∀ k ≤ p.length, r.c k = 0) ∧
    (∀ i < p.length, digit p i = digit (pairs y) i / 2) := by
  have ylen : y.length = p.length := by have := r.size; omega
  have plen_eq : (pairs y).length = p.length := by rw [pairs_length, ylen]
  -- First prove symmetrically from outside in: for all k ≤ p.length / 2, c k = 0 ∧ c (L - k) = 0
  have outer_zero : ∀ k, k ≤ p.length / 2 → r.c k = 0 ∧ r.c (p.length - k) = 0 := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨r.init, by simpa using stay⟩
    | succ j ih =>
      have ⟨cj, cLj⟩ := ih (by omega)
      have jlt : j < p.length := by omega
      have symj := sym j jlt
      have col_lo := r.col j jlt
      have col_hi := r.col (p.length - 1 - j) (by omega)
      rw [← symj, show p.length - 1 - j + 1 = p.length - j by omega] at col_hi
      have bd_lo := r.bound j jlt
      have bd_hi := r.bound (p.length - 1 - j) (by omega)
      have bit_lo := r.bit (j + 1)
      have bit_hi := r.bit (p.length - 1 - j)
      have qj := ef j (by omega)
      have pq := pair_at y j (by omega)
      rw [show y.length - 1 - j = p.length - 1 - j by omega] at pq
      rw [cj] at col_lo
      rw [cLj] at col_hi
      -- From col_hi: digit p j + c (L - 1 - j) = digit y (L - 1 - j) < 10
      -- So digit p j < 10, hence col_lo forces c (j + 1) = 0 and digit y j = digit p j!
      -- Then q_j = digit y j + digit y (L - 1 - j) = 2 * digit p j + c (L - 1 - j),
      -- and q_j % 2 = 0 forces c (L - 1 - j) = 0!
      have hj1 : r.c (j + 1) = 0 := by omega
      have hLj1 : r.c (p.length - (j + 1)) = 0 := by
        rw [show p.length - (j + 1) = p.length - 1 - j by omega]
        omega
      exact ⟨hj1, hLj1⟩
  have all_zero : ∀ k ≤ p.length, r.c k = 0 := by
    intro k hk
    by_cases h : k ≤ p.length / 2
    · exact (outer_zero k h).1
    · have h2 : p.length - k ≤ p.length / 2 := by omega
      have z := (outer_zero (p.length - k) h2).2
      rw [show p.length - (p.length - k) = k by omega] at z
      exact z
  refine ⟨all_zero, ?_⟩
  intro i hi
  have col_lo := r.col i hi
  have col_hi := r.col (p.length - 1 - i) (by omega)
  have symi := sym i hi
  rw [← symi, show p.length - 1 - i + 1 = p.length - i by omega] at col_hi
  have c1 := all_zero i (by omega)
  have c2 := all_zero (i + 1) (by omega)
  have c3 := all_zero (p.length - 1 - i) (by omega)
  have c4 := all_zero (p.length - i) (by omega)
  have pq := pair_at y i (by omega)
  rw [show y.length - 1 - i = p.length - 1 - i by omega] at pq
  omega

/-- Universal Even-`F` Stay-Halving Theorem:
    A Stay (`S`) step into `F_even` has zero carries, halves the row entrywise, and implies `Free (row x)`. -/
theorem decimal_even_F_stay_halving (x : Nat) (pos : 0 < x)
    (stay : width (reverseAdd x) = width x)
    (ef : EvenFree (row (reverseAdd x))) :
    (∀ i < width x, digit (row x) i = digit (row (reverseAdd x)) i / 2) ∧
    Free (row x) := by
  obtain ⟨⟨r⟩, good, sym, _⟩ := real_run x pos
  have wx : width x = (pairs (digits 10 x)).length := (pairs_length _).symm
  have sz : width (reverseAdd x) = (pairs (digits 10 x)).length + r.c (pairs (digits 10 x)).length := r.size
  have cL : r.c (pairs (digits 10 x)).length = 0 := by omega
  have ⟨_, half⟩ := stay_even_free_zero_carries r good sym cL ef
  refine ⟨?_, ?_⟩
  · intro i hi
    exact half i (by omega)
  · intro i hi
    have hiw : i < width x := by unfold row at hi; rw [pairs_length] at hi; exact hi
    have h1 := half i (by omega)
    have h2 := ef i (by unfold row; rw [pairs_length]; unfold width at stay hiw; omega)
    unfold row at h1 h2 ⊢
    omega

/-- Corollary: NO First-`F` transition (`¬ Free (row x) ∧ Free (row (reverseAdd x))`)
    can EVER enter the exponential slice `F_even` (`4 * 5^(⌊W/2⌋ - 1)` rows) via a Stay (`S`) step! -/
theorem decimal_even_F_no_first_stay (x : Nat) (pos : 0 < x)
    (not_free : ¬ Free (row x))
    (ef : EvenFree (row (reverseAdd x))) :
    width (reverseAdd x) = width x + 1 := by
  obtain ⟨g, hbit, hlen⟩ := DepthFamily.delta x pos
  by_cases hg : g = 0
  · exfalso
    have stay : width (reverseAdd x) = width x := by omega
    exact not_free (decimal_even_F_stay_halving x pos stay ef).2
  · omega

/-- Exponential Zero-Depth First-`F` Exclusion inside `F_even`:
    Any First-`F` entry into `F_even` must grow (`G`) and therefore possesses a nonnegative
    alternating quotient `z_0 = 0, z_i + z_{i+1} = q_i` (`z_i < 10`); in particular `q_0 ≤ q_1`!
    This immediately excludes ALL `y ∈ F_even` with `q_1 < q_0` (30% of `F_even`, i.e.,
    `(6/5) * 5^(⌊W/2⌋ - 1)` distinct rows at every width `W ≥ 4`) from First-`F` for EVERY `n > 0`! -/
theorem decimal_even_F_first_implies_alt_quotient (x : Nat) (pos : 0 < x)
    (not_free : ¬ Free (row x))
    (ef : EvenFree (row (reverseAdd x))) :
    width (reverseAdd x) = width x + 1 ∧
    (∃ z : Nat → Nat, z 0 = 0 ∧
      ∀ i < width x, z (i + 1) < 10 ∧ z i + z (i + 1) = digit (row (reverseAdd x)) i) ∧
    (2 ≤ width (reverseAdd x) → digit (row (reverseAdd x)) 0 ≤ digit (row (reverseAdd x)) 1) := by
  have grow := decimal_even_F_no_first_stay x pos not_free ef
  obtain ⟨⟨r⟩, good, sym, ppos⟩ := real_run x pos
  have wx : width x = (pairs (digits 10 x)).length := (pairs_length _).symm
  have sz : width (reverseAdd x) = (pairs (digits 10 x)).length + r.c (pairs (digits 10 x)).length := r.size
  have cL : r.c (pairs (digits 10 x)).length = 1 := by omega
  have freeY : Free (pairs (digits 10 (reverseAdd x))) := fun i hi => (ef i hi).1
  have reg := GrowthCode.regular r good sym cL freeY
  have hz : ∀ i < width x, (code r (i + 1) - 1) < 10 ∧
      (code r i - 1) + (code r (i + 1) - 1) = digit (row (reverseAdd x)) i := by
    intro i hi
    have hi' : i < (pairs (digits 10 x)).length := by omega
    have rd := GrowthCode.read r good sym cL i hi'
    have ri := reg i (by omega)
    have ri1 := reg (i + 1) (by omega)
    have sw : swapEdge (code r (i + 1)) = code r (i + 1) := by
      unfold swapEdge
      split <;> try split
      all_goals omega
    rw [sw] at rd
    unfold row
    omega
  refine ⟨grow, ⟨fun i => code r i - 1, rfl, hz⟩, ?_⟩
  intro hge
  by_cases h1 : width x = 1
  · have symY := (real_run (reverseAdd x) (span x 1 pos).1).2.2.1 0
      (by rw [pairs_length]; unfold width at hge; omega)
    rw [Nat.sub_zero, show (pairs (digits 10 (reverseAdd x))).length - 1 = 1 by rw [pairs_length]; unfold width at grow h1; omega] at symY
    unfold row; omega
  · have z0 := (hz 0 (by omega)).2
    have z1 := (hz 1 (by omega)).2
    have c0 : code r 0 - 1 = 0 := rfl
    have c01 : code r (0 + 1) = code r 1 := rfl
    omega

/-- Every odd-width constant row `(r, r, ..., r)` must have even `r` (center sum `2 * d_c`). -/
theorem odd_const_row_even {r x : Nat} (h : OddConstRow r x) : r % 2 = 0 := by
  obtain ⟨hodd, hge, hconst⟩ := h
  unfold width at hodd hge
  let m := (digits 10 x).length / 2
  have hm : m < width x := by unfold width; omega
  have hc := hconst m hm
  unfold row at hc
  rw [pair_at (digits 10 x) m (by omega)] at hc
  have heq : (digits 10 x).length - 1 - m = m := by omega
  rw [heq] at hc
  omega

/-- Every constant row of width `≥ 3` on a positive integer has `1 ≤ r` (leading digit `≥ 1`). -/
private theorem odd_const_row_pos {r x : Nat} (pos : 0 < x) (h : OddConstRow r x) : 1 ≤ r := by
  obtain ⟨_, hge, hconst⟩ := h
  have hlast := hconst (width x - 1) (by omega)
  have ⟨⟨_⟩, good, _, _⟩ := real_run x pos
  have gl := (good (width x - 1) (by rw [pairs_length]; unfold width at hge ⊢; omega)).2
    (by rw [pairs_length]; unfold width at hge ⊢; omega)
  unfold row at hlast
  omega

/-- No Growth (`G`) step can EVER land on an odd-width constant row `(r, ..., r)` with `r < 10`!
    Proof: `GrowthCode.read` forces `code r` to alternate `1, r+1, 1, r+1, ...`, while `GrowthCode.cell`
    forces `code r (m+1) = code r m`, yielding `r = 0`, contradicting `1 ≤ r`. -/
theorem decimal_odd_const_row_no_growth (x : Nat) (pos : 0 < x)
    (grow : width (reverseAdd x) = width x + 1)
    {r : Nat} (hr : r < 10) (h : OddConstRow r (reverseAdd x)) : False := by
  have rpos : 1 ≤ r := odd_const_row_pos (span x 1 pos).1 h
  obtain ⟨hodd, hge, hconst⟩ := h
  obtain ⟨⟨run⟩, good, sym, _⟩ := real_run x pos
  have wx : width x = (pairs (digits 10 x)).length := (pairs_length _).symm
  have sz : width (reverseAdd x) = (pairs (digits 10 x)).length + run.c (pairs (digits 10 x)).length := run.size
  have cL : run.c (pairs (digits 10 x)).length = 1 := by omega
  have freeY : Free (pairs (digits 10 (reverseAdd x))) := by
    intro i hi
    rw [pairs_length] at hi
    have hc := hconst i hi
    unfold row at hc
    omega
  have reg := GrowthCode.regular run good sym cL freeY
  -- Prove alternating values of `code run i`: even i => 1, odd i => r + 1!
  have alt : ∀ i ≤ (pairs (digits 10 x)).length,
      (i % 2 = 0 → code run i = 1) ∧ (i % 2 = 1 → code run i = r + 1) := by
    intro i hi
    induction i with
    | zero =>
      exact ⟨fun _ => rfl, fun h => by omega⟩
    | succ j ih =>
      have ⟨he, ho⟩ := ih (by omega)
      have rd := GrowthCode.read run good sym cL j (by omega)
      have hcj := hconst j (by unfold width at *; omega)
      unfold row at hcj
      have rj1 := reg (j + 1) hi
      have sw : swapEdge (code run (j + 1)) = code run (j + 1) := by
        unfold swapEdge
        split <;> try split
        all_goals omega
      rw [hcj, sw] at rd
      refine ⟨fun hpar => ?_, fun hpar => ?_⟩
      · have := ho (by omega); omega
      · have := he (by omega); omega
  -- Let m = width x / 2 ≥ 1 (since width x = 2m is even and width (reverseAdd x) = 2m + 1 ≥ 3).
  let m := (pairs (digits 10 x)).length / 2
  have hlen : (pairs (digits 10 x)).length = 2 * m := by omega
  have hm : 1 ≤ m := by omega
  have sym_mid := (GrowthCode.cell run good sym (m - 1) (by omega)).2.1
  rw [show (pairs (digits 10 x)).length - (m - 1) = m + 1 by omega,
      show m - 1 + 1 = m by omega] at sym_mid
  have rm := reg m (by omega)
  have swm : swapEdge (code run m) = code run m := by
    unfold swapEdge
    split <;> try split
    all_goals omega
  rw [swm] at sym_mid
  have am := alt m (by omega)
  have am1 := alt (m + 1) (by omega)
  by_cases mp : m % 2 = 0
  · have h1 := am.1 mp
    have h2 := am1.2 (by omega)
    omega
  · have h1 := am.2 (by omega)
    have h2 := am1.1 (by omega)
    omega

/-- Any single predecessor of `OddConstRow r` (`r < 10`) MUST be a Stay step from `OddConstRow (r / 2)`! -/
theorem decimal_odd_const_row_pred (x : Nat) (pos : 0 < x)
    {r : Nat} (hr : r < 10) (h : OddConstRow r (reverseAdd x)) :
    OddConstRow (r / 2) x := by
  have reven : r % 2 = 0 := odd_const_row_even h
  obtain ⟨g, hbit, hlen⟩ := DepthFamily.delta x pos
  by_cases hg : g = 1
  · exfalso
    exact decimal_odd_const_row_no_growth x pos (by omega) hr h
  · have stay : width (reverseAdd x) = width x := by omega
    have ef : EvenFree (row (reverseAdd x)) := by
      intro i hi
      unfold row at hi
      rw [pairs_length] at hi
      have hc := h.2.2 i hi
      exact ⟨by omega, by omega⟩
    have ⟨half, _⟩ := decimal_even_F_stay_halving x pos stay ef
    have hodd := h.1
    have hge := h.2.1
    refine ⟨by omega, by omega, ?_⟩
    intro i hi
    rw [half i hi, h.2.2 i (by omega)]

/-- UNIVERSAL ODD-WIDTH CONSTANT-ROW EXCLUSION THEOREM:
    For EVERY positive integer `n > 0`, EVERY `t ≥ 3`, and EVERY `r < 10`,
    `row (decimalOrbit n t)` is NEVER an odd-width constant row `(r, r, ..., r)`! -/
theorem decimal_odd_const_row_bound (n t r : Nat) (pos : 0 < n) (ht : 3 ≤ t) (hr : r < 10) :
    ¬ OddConstRow r (decimalOrbit n t) := by
  intro h
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 3 := ⟨t - 3, by omega⟩
  have pos0 : 0 < decimalOrbit n k := (span n k pos).1
  have pos1 : 0 < decimalOrbit n (k + 1) := (span n (k + 1) pos).1
  have pos2 : 0 < decimalOrbit n (k + 2) := (span n (k + 2) pos).1
  have h2 : OddConstRow (r / 2) (decimalOrbit n (k + 2)) :=
    decimal_odd_const_row_pred (decimalOrbit n (k + 2)) pos2 hr h
  have h1 : OddConstRow (r / 2 / 2) (decimalOrbit n (k + 1)) :=
    decimal_odd_const_row_pred (decimalOrbit n (k + 1)) pos1 (by omega) h2
  have h0 : OddConstRow (r / 2 / 2 / 2) (decimalOrbit n k) :=
    decimal_odd_const_row_pred (decimalOrbit n k) pos0 (by omega) h1
  have e3 := odd_const_row_even h
  have e2 := odd_const_row_even h2
  have e1 := odd_const_row_even h1
  have e0 := odd_const_row_even h0
  have p0 := odd_const_row_pos pos0 h0
  omega

/-- ALL-TIME EXCLUSION ON 196:
    For EVERY `t : Nat` and EVERY `r < 10`, `decimalOrbit 196 t` NEVER hits an odd-width constant row `(r, ..., r)`. -/
theorem decimal_196_avoids_odd_const_rows (t r : Nat) (hr : r < 10) :
    ¬ OddConstRow r (decimalOrbit 196 t) := by
  by_cases ht : 3 ≤ t
  · exact decimal_odd_const_row_bound 196 t r (by decide) ht hr
  · have hcases : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · intro h
      have h0 := h.2.2 0 (by decide)
      have h1 := h.2.2 1 (by decide)
      have v0 : digit (row (decimalOrbit 196 0)) 0 = 7 := by decide
      have v1 : digit (row (decimalOrbit 196 0)) 1 = 18 := by decide
      omega
    · intro h
      have h0 := h.2.2 0 (by decide)
      have v0 : digit (row (decimalOrbit 196 1)) 0 = 15 := by decide
      omega
    · intro h
      have hw : width (decimalOrbit 196 2) % 2 = 0 := by decide
      have := h.1; omega

/-- Reduction of Even-Width `Q^(2)_{2m} = (2, 4, ..., 4, 2)` under Stay (`S`) directly to
    `Continuum.decimal_even_flat_depth` (`Q^(1)_{2m} = (1, 2, ..., 2, 1)`):
    No Stay (`S`) step at `t ≥ 6` can EVER land on `Q^(2)_{2m}`! -/
theorem decimal_q2_even_no_stay_depth6 (n : Nat) (pos : 0 < n)
    (stay : width (decimalOrbit n 6) = width (decimalOrbit n 5)) :
    ¬ EvenQ2 (decimalOrbit n 6) := by
  intro h
  obtain ⟨heven, hge, hout, hint⟩ := h
  have pos5 : 0 < decimalOrbit n 5 := (span n 5 pos).1
  have eq6 : decimalOrbit n 6 = reverseAdd (decimalOrbit n 5) := rfl
  have ef : EvenFree (row (reverseAdd (decimalOrbit n 5))) := by
    intro i hi
    unfold row at hi; rw [pairs_length] at hi
    change i < width (decimalOrbit n 6) at hi
    change digit (row (decimalOrbit n 6)) i < 10 ∧ digit (row (decimalOrbit n 6)) i % 2 = 0
    by_cases i0 : i = 0
    · subst i0; unfold outer at hout; unfold row; exact ⟨by omega, by omega⟩
    · by_cases il : i + 1 = width (decimalOrbit n 6)
      · have sym6 := (real_run (decimalOrbit n 6) (span n 6 pos).1).2.2.1 0 (by rw [pairs_length]; unfold width at hge; omega)
        rw [Nat.sub_zero, show (pairs (digits 10 (decimalOrbit n 6))).length - 1 = i by rw [pairs_length]; unfold width at il; omega] at sym6
        unfold outer at hout; unfold row; omega
      · have := hint i (by omega) (by omega); exact ⟨by omega, by omega⟩
  have stay' : width (reverseAdd (decimalOrbit n 5)) = width (decimalOrbit n 5) := stay
  have ⟨half, _⟩ := decimal_even_F_stay_halving (decimalOrbit n 5) pos5 stay' ef
  have h5_even : width (decimalOrbit n 5) % 2 = 0 := by omega
  have h5_flat : Flat.Target (decimalOrbit n 5) := by
    refine ⟨?_, ?_⟩
    · change digit (row (decimalOrbit n 5)) 0 = 1
      rw [half 0 (by omega)]
      change digit (row (decimalOrbit n 6)) 0 / 2 = 1
      unfold outer at hout; unfold row; omega
    · intro i hi0 hilt
      rw [half i (by omega)]
      change digit (row (decimalOrbit n 6)) i / 2 = 2
      rw [hint i hi0 (by omega)]
  exact decimal_even_flat_depth n pos h5_even h5_flat

/-- Exact 18-state `Continuum.Flat.St` invariant pool for the Growth parent of `Q^(2)_{2m} = (2, 4, ..., 4, 2)`
    (whose entries lie in `{2, 11}` with outer pair `11` and `slow 11 = 3`). -/
def q2Pool : List Flat.St := [
  ([(0, 0, 10)], 11),
  ([(0, 1, 10)], 6),
  ([(1, 0, 10)], 7),
  ([(1, 1, 10)], 0),
  ([(0, 1, 10), (0, 1, 10)], 3),
  ([(0, 0, 10), (1, 0, 10), (1, 0, 10)], 0),
  ([(0, 1, 10), (0, 0, 10), (0, 1, 10)], 2),
  ([(0, 1, 10), (0, 1, 10), (0, 0, 10)], 2),
  ([(0, 1, 10), (1, 1, 10), (0, 1, 10)], 4),
  ([(0, 1, 10), (1, 1, 10), (1, 1, 10)], 9),
  ([(1, 0, 10), (0, 0, 10), (0, 0, 10)], 5),
  ([(1, 0, 10), (1, 0, 10), (0, 0, 10)], 10),
  ([(1, 0, 10), (1, 0, 10), (1, 0, 10)], 10),
  ([(1, 0, 10), (1, 1, 10), (0, 1, 10)], 7),
  ([(1, 1, 10), (0, 1, 10), (0, 1, 10)], 3),
  ([(1, 1, 10), (1, 0, 10), (1, 0, 10)], 0),
  ([(1, 1, 10), (1, 1, 10), (0, 1, 10)], 8),
  ([(1, 1, 10), (1, 1, 10), (1, 0, 10)], 0)
]

private theorem q2Pool_start :
    (List.range 4).all (fun k =>
      (Flat.move 0 11 (Flat.init k)).all (fun t => q2Pool.contains t)) = true := by
  decide +kernel

private theorem q2Pool_closed :
    q2Pool.all (fun s =>
      decide (Flat.mid s.2 s.1 ≠ 2) &&
      (Flat.move 1 2 s ++ Flat.move 1 11 s).all (fun t => q2Pool.contains t)) = true := by
  decide +kernel

private theorem flat_move_interior (i q : Nat) (s : Flat.St) (hi : 0 < i) :
    Flat.move i q s = Flat.move 1 q s := by
  have aux : ∀ (l : List Frame) (q z : Nat), Flat.next i q z l = Flat.next 1 q z l := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons a rest ih =>
      intro q z
      simp only [Flat.next]
      have eq1 : Strip.next i q a = Strip.next 1 q a := by
        unfold Strip.next
        have hi0 : (i = 0) = False := by simp; omega
        simp [hi0]
      rw [eq1]
      congr 1
      funext p
      rw [ih p.1 z]
  exact aux s.1 q s.2

/-- Every Growth (`G`) parent of `EvenQ2` (`(2, 4, ..., 4, 2)`) has outer sum `11` and all pair sums in `{2, 11}`. -/
private theorem q2_growth_parent (x : Nat) (pos : 0 < x)
    (grow : width (reverseAdd x) = width x + 1) (h : EvenQ2 (reverseAdd x)) :
    outer x = 11 ∧ ∀ i < width x, digit (row x) i = 2 ∨ digit (row x) i = 11 := by
  obtain ⟨heven, hge, hout, hint⟩ := h
  obtain ⟨⟨r⟩, good, sym, ppos⟩ := real_run x pos
  have wx : width x = (pairs (digits 10 x)).length := (pairs_length _).symm
  have sz : width (reverseAdd x) = (pairs (digits 10 x)).length + r.c (pairs (digits 10 x)).length := r.size
  have cL : r.c (pairs (digits 10 x)).length = 1 := by omega
  have freeY : Free (pairs (digits 10 (reverseAdd x))) := by
    intro i hi
    rw [pairs_length] at hi
    by_cases i0 : i = 0
    · subst i0; unfold outer at hout; omega
    · by_cases il : i + 1 = width (reverseAdd x)
      · have symY := (real_run (reverseAdd x) (span x 1 pos).1).2.2.1 0 (by rw [pairs_length]; unfold width at hge; omega)
        rw [Nat.sub_zero, show (pairs (digits 10 (reverseAdd x))).length - 1 = i by rw [pairs_length]; unfold width at il; omega] at symY
        unfold outer at hout; omega
      · have := hint i (by omega) (by unfold width at il ⊢; omega); unfold row at this; omega
  have reg := GrowthCode.regular r good sym cL freeY
  -- Show `code r (i + 1) = 3` for all `i < p.length`!
  have z3 : ∀ i < (pairs (digits 10 x)).length, code r (i + 1) = 3 := by
    intro i hi
    induction i with
    | zero =>
      have rd := GrowthCode.read r good sym cL 0 hi
      have r1 := reg (0 + 1) (by omega)
      have sw : swapEdge (code r (0 + 1)) = code r (0 + 1) := by
        unfold swapEdge
        split <;> try split
        all_goals omega
      unfold outer at hout
      rw [code, sw, hout] at rd
      omega
    | succ j ih =>
      have rd := GrowthCode.read r good sym cL (j + 1) hi
      have rj2 := reg (j + 1 + 1) (by omega)
      have sw : swapEdge (code r (j + 1 + 1)) = code r (j + 1 + 1) := by
        unfold swapEdge
        split <;> try split
        all_goals omega
      have h4 := hint (j + 1) (by omega) (by omega)
      unfold row at h4
      rw [ih (by omega), sw, h4] at rd
      omega
  have lo0 := r.col 0 ppos
  rw [r.init] at lo0
  have hi0 := r.col ((pairs (digits 10 x)).length - 1) (by omega)
  have s0 := sym 0 ppos
  rw [Nat.sub_zero] at s0
  rw [← s0, show (pairs (digits 10 x)).length - 1 + 1 = (pairs (digits 10 x)).length by omega, cL] at hi0
  have bd0 := r.bound 0 ppos
  have bdh := r.bound ((pairs (digits 10 x)).length - 1) (by omega)
  have bit1 := r.bit 1
  have bith := r.bit ((pairs (digits 10 x)).length - 1)
  have p0_eq : digit (pairs (digits 10 (reverseAdd x))) 0 = 2 := hout
  rw [pair_at _ 0 (by unfold width at hge; omega), Nat.sub_zero,
      show (digits 10 (reverseAdd x)).length - 1 = (pairs (digits 10 x)).length by unfold width at sz; omega,
      r.last, cL] at p0_eq
  refine ⟨?_, ?_⟩
  · unfold outer; omega
  · intro i hi
    have lt : i < (pairs (digits 10 x)).length := by omega
    have a := z3 i lt
    have b := r.bit (i + 1)
    have c := r.bit ((pairs (digits 10 x)).length - i)
    have d := r.col i lt
    have e := r.bound i lt
    have f := r.bit i
    rw [code] at a
    unfold row
    omega

/-- No Growth (`G`) step at `t ≥ 5` can EVER land on `Q^(2)_{2m} = (2, 4, ..., 4, 2)`! -/
theorem decimal_q2_even_no_growth_depth5 (n : Nat) (pos : 0 < n)
    (grow : width (decimalOrbit n 5) = width (decimalOrbit n 4) + 1) :
    ¬ EvenQ2 (decimalOrbit n 5) := by
  intro h
  have pos4 : 0 < decimalOrbit n 4 := (span n 4 pos).1
  have grow' : width (reverseAdd (decimalOrbit n 4)) = width (decimalOrbit n 4) + 1 := grow
  have ⟨head, bin⟩ := q2_growth_parent (decimalOrbit n 4) pos4 grow' h
  have heven := h.1
  let m := width (decimalOrbit n 4) / 2
  have size : width (decimalOrbit n 4) = 2 * m + 1 := by omega
  have lim := (span n 4 pos).2.2
  rw [head, show slow 11 = 3 by rfl] at lim
  have positive : 0 < width n := by
    have p := (real_run n pos).2.2.2
    rwa [pairs_length] at p
  have mp : 0 < m := by
    by_cases hm : 0 < m
    · exact hm
    · exfalso
      have h1 : width (decimalOrbit n 4) = 1 := by omega
      have h0 : digit (row (decimalOrbit n 4)) 0 = 11 := head
      unfold row at h0
      rw [pair_at _ 0 (by unfold width at h1; omega), show (digits 10 (decimalOrbit n 4)).length - 1 - 0 = 0 by unfold width at h1; omega] at h0
      omega
  obtain ⟨k, lt, s, a, adv, close⟩ := Flat.lastGrowth n m 4 pos (by omega) size
  have inv (j : Nat) (hj : j + 1 ≤ m) : s (j + 1) ∈ q2Pool := by
    induction j with
    | zero =>
      have b := adv 0 mp
      change digit (row (decimalOrbit n 4)) 0 = 11 at head
      rw [a, head] at b
      have hk := List.all_eq_true.mp q2Pool_start k (List.mem_range.mpr lt)
      exact List.contains_iff_mem.mp (List.all_eq_true.mp hk _ b)
    | succ j ih =>
      have old := ih (by omega)
      have ok := List.all_eq_true.mp q2Pool_closed _ old
      rw [Bool.and_eq_true] at ok
      have b := adv (j + 1) hj
      rw [flat_move_interior (j + 1) _ _ (by omega)] at b
      apply List.contains_iff_mem.mp
      apply List.all_eq_true.mp ok.2
      rcases bin (j + 1) (by omega) with l | l
      · rw [l] at b; exact List.mem_append_left _ b
      · rw [l] at b; exact List.mem_append_right _ b
  have fin := inv (m - 1) (by omega)
  rw [show m - 1 + 1 = m by omega] at fin
  have ok := List.all_eq_true.mp q2Pool_closed _ fin
  rw [Bool.and_eq_true] at ok
  have v := of_decide_eq_true ok.1
  rw [close] at v
  have bm := bin m (by omega)
  unfold row width at *
  rw [pair_at _ _ (by omega), show (digits 10 (decimalOrbit n 4)).length - 1 - m = m by omega] at bm v
  omega

/-- COMPLETE UNIVERSAL EXCLUSION OF EVEN-WIDTH `Q^(2)_{2m} = (2, 4, ..., 4, 2)`:
    For EVERY positive integer `n > 0` and EVERY `t ≥ 6`, `¬ EvenQ2 (decimalOrbit n t)`! -/
theorem decimal_q2_even_bound (n t : Nat) (pos : 0 < n) (ht : 6 ≤ t) :
    ¬ EvenQ2 (decimalOrbit n t) := by
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 6 := ⟨t - 6, by omega⟩
  have shift : ∀ j, decimalOrbit n (k + j) = decimalOrbit (decimalOrbit n k) j := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      show reverseAdd (decimalOrbit n (k + j)) = reverseAdd (decimalOrbit (decimalOrbit n k) j)
      rw [ih]
  rw [shift 6]
  have posk : 0 < decimalOrbit n k := (span n k pos).1
  have pos5 : 0 < decimalOrbit (decimalOrbit n k) 5 := (span _ 5 posk).1
  obtain ⟨g, hbit, hlen⟩ := DepthFamily.delta (decimalOrbit (decimalOrbit n k) 5) pos5
  change width (decimalOrbit (decimalOrbit n k) 6) = width (decimalOrbit (decimalOrbit n k) 5) + g at hlen
  by_cases hg : g = 0
  · exact decimal_q2_even_no_stay_depth6 (decimalOrbit n k) posk (by omega)
  · have grow : width (decimalOrbit (decimalOrbit n k) 6) = width (decimalOrbit (decimalOrbit n k) 5) + 1 := by omega
    have eq6 : decimalOrbit (decimalOrbit n k) 6 = decimalOrbit (decimalOrbit (decimalOrbit n k) 1) 5 := by
      have s2 : ∀ j, decimalOrbit (decimalOrbit n k) (1 + j) = decimalOrbit (decimalOrbit (decimalOrbit n k) 1) j := by
        intro j
        induction j with
        | zero => rfl
        | succ j ih =>
          show reverseAdd (decimalOrbit (decimalOrbit n k) (1 + j)) = reverseAdd (decimalOrbit (decimalOrbit (decimalOrbit n k) 1) j)
          rw [ih]
      exact s2 5
    have eq5 : decimalOrbit (decimalOrbit n k) 5 = decimalOrbit (decimalOrbit (decimalOrbit n k) 1) 4 := by
      have s2 : ∀ j, decimalOrbit (decimalOrbit n k) (1 + j) = decimalOrbit (decimalOrbit (decimalOrbit n k) 1) j := by
        intro j
        induction j with
        | zero => rfl
        | succ j ih =>
          show reverseAdd (decimalOrbit (decimalOrbit n k) (1 + j)) = reverseAdd (decimalOrbit (decimalOrbit (decimalOrbit n k) 1) j)
          rw [ih]
      exact s2 4
    rw [eq6] at grow ⊢
    rw [eq5] at grow
    exact decimal_q2_even_no_growth_depth5 (decimalOrbit (decimalOrbit n k) 1) (span _ 1 posk).1 grow

/-- ALL-TIME EXCLUSION OF `Q^(2)_{2m} = (2, 4, ..., 4, 2)` ON 196:
    For EVERY `t : Nat`, `¬ EvenQ2 (decimalOrbit 196 t)`! -/
theorem decimal_196_avoids_q2_even (t : Nat) : ¬ EvenQ2 (decimalOrbit 196 t) := by
  by_cases ht : 6 ≤ t
  · exact decimal_q2_even_bound 196 t (by decide) ht
  · have hcases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · intro h; have h1 : width (decimalOrbit 196 0) % 2 = 1 := by decide
      have h2 := h.1; omega
    · intro h; have h1 : width (decimalOrbit 196 1) % 2 = 1 := by decide
      have h2 := h.1; omega
    · intro h; have h1 : outer (decimalOrbit 196 2) = 6 := by decide
      have h2 := h.2.2.1; omega
    · intro h; have h1 : outer (decimalOrbit 196 3) = 13 := by decide
      have h2 := h.2.2.1; omega
    · intro h; have h1 : width (decimalOrbit 196 4) % 2 = 1 := by decide
      have h2 := h.1; omega
    · intro h; have h1 : width (decimalOrbit 196 5) % 2 = 1 := by decide
      have h2 := h.1; omega

end FlatExclusions
end Continuum

#print axioms Continuum.FlatExclusions.decimal_even_F_stay_halving
#print axioms Continuum.FlatExclusions.decimal_even_F_no_first_stay
#print axioms Continuum.FlatExclusions.decimal_even_F_first_implies_alt_quotient
#print axioms Continuum.FlatExclusions.decimal_odd_const_row_bound
#print axioms Continuum.FlatExclusions.decimal_196_avoids_odd_const_rows
#print axioms Continuum.FlatExclusions.decimal_q2_even_bound
#print axioms Continuum.FlatExclusions.decimal_196_avoids_q2_even
