# Handoff — Decimal 196 Closure Investigation (`2026-12-17_0007_agent`)

- **Run path:** `.\research\agent_results\196-closure\2026-12-17_0007_agent`
- **Verdict:** **OPEN** (196 avoidance remains unsettled; no verified palindrome hit; all §2–§3 obligations, Lean First Lemma, five additional all-width Lean theorems, control dissections, and structural obstructions on local/regular invariants are delivered and verified).
- **Brief:** `.\research\196_CLOSURE_AGENT_BRIEF.md`
- **Full Proof & Dependency Audit:** [proofs/GROWTH_CODE_AND_BARRIER_PROOFS.md](proofs/GROWTH_CODE_AND_BARRIER_PROOFS.md)

---

## 1. Strongest Verified Results

### A. Seven New All-Width Lean 4 Theorems (0 errors, 0 warnings, standard axioms only)
Verified via `lake env lean` against `formal/` with `#print axioms` showing only `[propext, Classical.choice, Quot.sound]`:

1. **[lean/GrowthCodeReduction.lean](lean/GrowthCodeReduction.lean):**
   - `growth_code_determines_block` (**§2 First Lemma**): Equal length and identical full ordered shifted growth codes `code r` at two genuine positive growth inputs `x₁, x₂` imply identical post-growth rows `row (T x₁) = row (T x₂)`, identical stay count `k₁ = k₂`, identical block safety (`Safe` and `Test`), identical next checkpoint row `row z₁ = row z₂`, and identical next checkpoint growth code — **explicitly covering consecutive growths `k = 0` where `z₁` and `z₂` may be distinct integers**.
   - `avoidance_from_2115_via_code`: Pure growth-code closure bridge directly to `∀ t > 0, ¬ IsPalindrome 10 (decimalOrbit 196 t)` from the verified 882-digit anchor at `t = 2115`.

2. **[lean/CarryPalindromicityAndGrowthCost.lean](lean/CarryPalindromicityAndGrowthCost.lean):**
   - `free_growth_palindromic_carries` & `asymmetric_carry_implies_stay0_safe`: Every growth input `x` whose output `T(x)` is carry-free (`x ∈ Bad_0`) MUST have a **100% palindromic outgoing carry vector** (`∀ i < width x, r.c (i + 1) = r.c (width x - i)`, i.e., `bits x` is a 0/1-palindrome with zero `9`s flanked by opposite carries). Equivalently, any single asymmetric carry position guarantees stay 0 is safe.
   - `odd_free_growth_alt_sums_zero`: Every **even-width** growth input (`width x = 2m`) producing an **odd-width** carry-free row `y = T(x)` forces **all three** alternating sums to vanish identically in $\mathbb{Z}$ (not merely mod 11): $\mathrm{altSum}(\mathrm{row}(y)) = 0$, $\mathrm{altSum}(\mathrm{digits}_{10}(y)) = 0$, and $\mathrm{altSum}(i \mapsto r.c(i+1)) = 0$.
   - `growth_step_cost_and_div11`: For every positive growth input `x`, `T(T(x)) + 99 * bits x = 11 * T(x)`, hence **`11 ∣ T(T(x))` unconditionally**.
   - `unified_block_equation`: For every legal block `Block x (d + 1) z` (`d ≤ 3`), `10 * z + 99 * (m + 10 * 2^d * bits x) = 110 * 2^d * T(x)` with `Below m (2^d)` and `Covered d m ↔ Safe (T x) d` (and for `d ≤ 2`, i.e., `k ≤ 3` stays, zero base-10 digit overlap between growth and stay carry layers, verified on all 1,417 such blocks of 196 up to `w = 1,680`).
   - `stay_free_no9_palindromic_carries`: Any stay step `x → T(x)` into a row with no `9`s also forces a 100% palindromic stay carry vector.

### B. Exact Dissection of All §2–§3 Controls & Structural Obstructions
- **First Concrete Test (`sub1` and `sub2` at width 882):**
  - Both `spectral_twins.comparison()` (`sub1`) and the entire `spectral_twins.matching_prefix(hw)` (`sub2`) family have **depth 0 (Garden of Eden — zero decimal predecessors)**; `sub2` contains `(0, 0, 5, 0, 0)` of the forbidden form `(0, 0, odd, 0, 0)`.
  - However, `sub2_at_2118` (`T^3(sub2)`, failing 1 step later at `2119`) has ancestry depth $\ge 6$ along alternate parent branches, and removing the odd pad restores depth $\ge 1$ while keeping offset-4 failure.
  - Moreover, the single 8-digit integer `69220010` matches the anchor prefix class `(6, 10, ...) → (13, 0, 5, 4, ...)`, avoids `(0, 0, odd, 0, 0)`, satisfies the `mod 11` phase, and hits `Free` in 2 steps (`130544513`, palindrome `445989544` at step 3) without representative switching.
- **Exact Collapse of Delayed Control (`1000206827388999999095750`):**
  - At `t = 290` (`w = 131`, 86 carries) → `t = 291` (69 carries, `max<10 = 3`, depth 291) → `t = 292` (`w = 132`, `mod 99 = 11`, `0` carries, no triple zeros), all 5 interior `9`s at `t = 291` sit between `≥ 10` flanks (`f_j = b_j = 1`, giving `u_j = 0`) and every remaining high sum sits beside small neighbors so `u_{j-1} + u_j ≤ 9` everywhere.
  - Meanwhile, real `196` itself hits `exc_u = 0` (`PalCarryGrowth`) at `t = 295, w = 130, k = 1`, refuting `exc_u > 0` as a universal invariant.
- **Regular / Local-Factor / Finite-Depth Obstructions:**
  - **100% 3-gram saturation (`6,859/6,859`) and 97.48% 4-gram saturation (`127,042/130,321`)** on real 196 (`t = 2115..4025`), covering `63/63` 3-grams and `61/62` 4-grams of `delayed_t291` → **no interior forbidden-factor SFT of order ≤ 3 can separate `{row(x_t) : t ≥ 2115}` from `Free`**.
  - **All 10 tested regular CEGAR partitions (`P0..P4`, `C1..C5`) fail** in 2–3 steps (`evidence/regular_cegar_results.json`, `evidence/repaired_sub2_kgrams_cegar2.json`).
  - **Myhill–Nerode lower bound:** Verified fooling clique of `M = 30` states from pure cross-splices of real `196` iterates `t = 1..34` (`evidence/stay_free_and_mn_bounds.json`).
  - **Backward `Bad` automaton & entropy (`evidence/bad_growth_code_pullback.json`):** Verified `Bad_0 ⊆ PalCarryGrowth` (all widths, empty DFA difference); exact minimal DFAs give `Bad_0` = 23 st ($\lambda_{\text{half}} = 12.4059$, collapsing in $u$-space to 10 st, $\lambda_u = 6.690745$), `Bad_1` = 88 st ($\lambda_{\text{half}} = 10.4066$), and `Pre1(Bad_0)` = 294 st ($\lambda_{\text{half}} = 12.3292$).

---

## 2. Exact Remaining Gap

Proving `Closed I` in `Anchor196.avoidance_from_2115` (or equivalently `avoidance_from_2115_via_code`) remains open. Every state-only local, regular, modular, spectral, and fixed-depth invariant tested is refuted either by `delayed` (`t = 287..292`) or by small delayed palindromes like `69220010` / `3980`. What is still missing is a genuinely **global, ancestry-coupled mechanism** using $P_0(z) = 7 + 18z + 7z^2$, the late depth bound $t \ge 2W + 348$, and canonical decimal normalization simultaneously to rule out an isolated vanishing carry layer $E_t(z) = 0$.

---

## 3. Exact Reproduction Commands

Run from the repository root (`.`):

```powershell
# 1. Baseline controls & Lean anchor
python -B -m research.spectral_twins
python -B -m research.checkpoint_controls
python -B -m unittest tests.test_width_return tests.test_ordered_ancestry tests.test_structural_separator

# 2. Verify Anchor196 + both new Lean 4 proof files (0 warnings, standard axioms only)
Set-Location formal
lake env lean ..\research\Anchor196.lean
lake env lean ..\research\agent_results\196-closure\2026-12-17_0007_agent\lean\GrowthCodeReduction.lean
lake env lean ..\research\agent_results\196-closure\2026-12-17_0007_agent\lean\CarryPalindromicityAndGrowthCost.lean
Set-Location ..

# 3. Reproduce all diagnostic & automaton evidence JSONs
$R = 'research\agent_results\196-closure\2026-12-17_0007_agent\experiments'
python -B "$R\analyze_anchor_and_controls.py"
python -B "$R\test_algebraic_and_code_invariants.py"
python -B "$R\test_checkpoint_backward_growth_code.py"
python -B "$R\test_regular_cegar.py"
python -B "$R\test_repaired_sub2_kgrams_and_cegar2.py"
python -B "$R\test_stay_free_and_mn_bounds.py"
```
