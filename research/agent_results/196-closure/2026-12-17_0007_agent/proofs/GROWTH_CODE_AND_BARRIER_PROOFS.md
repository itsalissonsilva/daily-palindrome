# Proofs, Dependency Audit, and Structural Barrier Analysis (`2026-12-17_0007_agent`)

**Verdict:** **OPEN** (196 avoidance remains unsettled; seven new all-width theorems have been formalized and verified in Lean 4 with standard axioms only, all §2–§3 controls have been dissected, and sharp structural obstructions on regular, local-factor, and depth-bounded invariants have been established).

---

## 1. Dependency Table (Imported vs. New Lean Proofs vs. Computations)

| Item | Status | Source / File | Axioms / Trust |
|---|---|---|---|
| `Continuum.avoidance_from_2115`, `grows_at_2115` | Imported & re-verified | `research/Anchor196.lean` | `[propext, Classical.choice, Quot.sound]` |
| `Continuum.decimal_width_return`, `decimal_endpoint_test`, `decimal_growth_code`, `decimal_free_growth`, `decimal_ordered_inverse`, `decimal_reverse_cost` | Imported | `formal/Continuum/{WidthReturn,EndpointTest,GrowthCode,OrderedInverse,ReverseCost}.lean` | Standard Lean axioms |
| **Theorem 1 (`growth_code_determines_block`)** — §2 First Lemma | **New Lean proof** | `lean/GrowthCodeReduction.lean` | `[propext, Classical.choice, Quot.sound]` |
| **Theorem 2 (`avoidance_from_2115_via_code`)** — Pure growth-code closure reduction | **New Lean proof** | `lean/GrowthCodeReduction.lean` | `[propext, Classical.choice, Quot.sound]` |
| **Theorem 3 (`free_growth_palindromic_carries` & `asymmetric_carry_implies_stay0_safe`)** | **New Lean proof** | `lean/CarryPalindromicityAndGrowthCost.lean` | `[propext, Classical.choice, Quot.sound]` |
| **Theorem 4 (`odd_free_growth_alt_sums_zero`)** — Exact `Int` alternating-sum vanishing | **New Lean proof** | `lean/CarryPalindromicityAndGrowthCost.lean` | `[propext, Classical.choice, Quot.sound]` |
| **Theorem 5 (`growth_step_cost_and_div11`)** — `T(T(x)) + 99 * bits x = 11 * T(x)` & `11 ∣ T(T(x))` | **New Lean proof** | `lean/CarryPalindromicityAndGrowthCost.lean` | `[propext, Classical.choice, Quot.sound]` |
| **Theorem 6 (`unified_block_equation`)** — Combined growth+stay bit-packed block identity | **New Lean proof** | `lean/CarryPalindromicityAndGrowthCost.lean` | `[propext, Classical.choice, Quot.sound]` |
| **Theorem 7 (`stay_free_no9_palindromic_carries`)** — Stay-into-`Free` without 9s ⇒ palindromic carries | **New Lean proof** | `lean/CarryPalindromicityAndGrowthCost.lean` | `[propext, Classical.choice, Quot.sound]` |
| Exact DFA `Bad_0 ⊆ PalCarryGrowth`, Perron constants (`λ(Bad_0_u) = 6.690745`, `λ(Bad_0_p) = 12.405946`, `λ(Bad_1_p) = 10.406592`) | Exact Python automaton computation | `experiments/test_checkpoint_backward_growth_code.py` | Python DFA product & minimization |
| Control anatomy (`sub1`, `sub2` depth 0; `sub2_at_2118` depth ≥ 6; `delayed_t287..292`; `196` 100% 3-gram & 97.48% 4-gram saturation; MN clique ≥ 30; CEGAR `P0..P4`, `C1..C5`) | Exact Python arithmetic & DFA replay | `experiments/*.py` | Direct integer arithmetic & `structural_separator` |

---

## 2. New Lean-Verified Theorems

### Theorem 1 (`GrowthCodeReduction.growth_code_determines_block`, §2 First Lemma)
Let $x_1, x_2 > 0$ be genuine growth inputs (`Block x₁ k₁ z₁` and `Block x₂ k₂ z₂`) with canonical runs $r_1, r_2$, equal length $\mathrm{width}(x_1) = \mathrm{width}(x_2)$, and identical shifted growth codes $\forall i \le \mathrm{width}(x_1),\; \mathrm{code}\; r_1\; i = \mathrm{code}\; r_2\; i$. Then:
1. **Identical post-growth rows:** $\mathrm{row}(T(x_1)) = \mathrm{row}(T(x_2))$.
2. **Identical stay count:** $k_1 = k_2$.
3. **Identical block safety and endpoint test:** $\mathrm{Safe}(T(x_1), k_1) \leftrightarrow \mathrm{Safe}(T(x_2), k_2)$ and $\mathrm{Test}(T(x_1), k_1, z_1) \leftrightarrow \mathrm{Test}(T(x_2), k_2, z_2)$.
4. **Identical next checkpoint row and growth code (including consecutive growths $k_1 = 0$ where $z_1$ and $z_2$ may be distinct integers):** $\mathrm{row}(z_1) = \mathrm{row}(z_2)$, $\mathrm{width}(z_1) = \mathrm{width}(z_2)$, and for any canonical runs $rz_1, rz_2$ of $z_1, z_2$, $\forall i \le \mathrm{width}(z_1),\; \mathrm{code}\; rz_1\; i = \mathrm{code}\; rz_2\; i$.

*Proof sketch:* For $i < w$, `GrowthCode.read` recovers `digit (row (T x)) i` from `code r i` and `swapEdge (code r (i+1))`; for $i = w$, mirror symmetry equates position $w$ to position $0$. Equal post-growth rows imply `T(y₁) = val (row y₁) = val (row y₂) = T(y₂)` by `decimal_mirror_add_correct`, forcing identical iterates from step 1 onward (and identical widths and rows at step 0), which forces $k_1 = k_2$, identical `Safe`/`Test`, and `row z₁ = row z₂`. When $k_1 = 0$, even if $z_1 = y_1 \neq y_2 = z_2$, `run_c_unique` forces identical carry sequences on the shared list `row z₁ = row z₂`, hence identical next growth codes. $\square$

### Theorem 2 (`GrowthCodeReduction.avoidance_from_2115_via_code`)
Any predicate $J(t, w, u)$ depending solely on time $t$, width $w$, and canonical growth code $u = \mathrm{code}\; r$ that holds at $(2115, 882, \mathrm{code}(x_{2115}))$ and satisfies block safety (`Test`) and closure under `Block x k z` implies $\forall t > 0,\; \neg \mathrm{IsPalindrome}_{10}(\mathrm{decimalOrbit}\; 196\; t)$.

### Theorem 3 (`CarryPalindromicity.free_growth_palindromic_carries`)
For every positive growth input $x$ (`Grows x`, run $r$):
$$\mathrm{Free}(\mathrm{row}(T(x))) \Longrightarrow \forall i < \mathrm{width}(x),\; r.c(i+1) = r.c(\mathrm{width}(x) - i).$$
In particular, the growth carry integer $\mathrm{bits}(x)$ is a binary-digit palindrome, and **a single asymmetric carry position** (a `9` flanked by opposite carries, i.e., `code r (i+1) ∈ {0, 11}`) suffices to guarantee $\neg \mathrm{Free}(\mathrm{row}(T(x)))$.

*Proof sketch:* `GrowthCode.regular` forces $1 \le \mathrm{code}\; r\; (i+1) \le 10$, so `swapEdge` fixes `code r (i+1)`. By `GrowthCode.cell`, $\mathrm{code}\; r\; (w - i) = \mathrm{code}\; r\; (i+1)$. Expanding both sides via `Sym (row x)` cancels `digit (row x) i + 1`, leaving $11 \, r.c(i+1) = 11 \, r.c(w - i)$. $\square$

### Theorem 4 (`CarryPalindromicity.odd_free_growth_alt_sums_zero`)
For every **even-width** growth input $x$ ($\mathrm{width}(x) = 2m$, so $T(x)$ has odd width $2m + 1$):
$$\mathrm{Free}(\mathrm{row}(T(x))) \Longrightarrow
\sum_{i=0}^{2m} (-1)^i p_i(T(x)) = 0 \;\land\;
\sum_{i=0}^{2m} (-1)^i d_i(T(x)) = 0 \;\land\;
\sum_{i=0}^{2m-1} (-1)^i r.c(i+1) = 0 \quad (\text{identically in } \mathbb{Z}).$$
*Proof sketch:* By `decimal_free_growth`, $p_i(T(x)) = u_i + u_{i+1}$ with $u_0 = u_{2m+1} = 0$, whose alternating sum telescopes identically to $0$. At odd width, $\mathrm{altSum}(\mathrm{row}(y)) = 2 \, \mathrm{altSum}(\mathrm{digits}(y))$, giving exact vanishing of the decimal-digit alternating sum. Pairing $i$ with $2m - 1 - i$ under Theorem 3 gives exact vanishing of the growth-carry alternating sum. $\square$

### Theorems 5 & 6 (`growth_step_cost_and_div11` & `unified_block_equation`)
1. For every positive growth input $x$: $T(T(x)) + 99 \, \mathrm{bits}(x) = 11 \, T(x)$, hence **$11 \mid T(T(x))$ unconditionally**.
2. For every legal width-return block `Block x (d + 1) z` ($d \le 3$):
   $$10 z + 99\big(m + 10 \cdot 2^d \, \mathrm{bits}(x)\big) = 110 \cdot 2^d \, T(x),$$
   with $\mathrm{Below}(m, 2^d)$ and $\mathrm{Covered}(d, m) \leftrightarrow \mathrm{Safe}(T(x), d)$. (For $d \le 2$, i.e. $k \le 3$ stays, `m` and `10 * 2^d * bits x` have disjoint base-10 bit layers `< 2^{d+1} ≤ 8`, verified across all 1,417 such blocks of 196 up to width 1,680.)

### Theorem 7 (`stay_free_no9_palindromic_carries`)
If a stay step $x \to T(x)$ produces a row with no `9`s (in particular a carry-free row with entries $\le 8$), then the stay carry vector of $x$ is also 100% palindromic: $\forall i < \mathrm{width}(x),\; r.c(i+1) = r.c(\mathrm{width}(x) - i)$.

---

## 3. Exact Analysis of the Controls & Why Local/Regular Invariants Fail

1. **First Concrete Test (`sub1` and `sub2` at width 882):**
   - Both `spectral_twins.comparison()` (`sub1`) and the entire `spectral_twins.matching_prefix(hw)` (`sub2`) family are **depth-0 Gardens of Eden** (`has_stay_parent = False, has_growth_parent = False`). In particular, `sub2` contains the forbidden factor `(0, 0, 5, 0, 0)` of the form `(0, 0, odd, 0, 0)`.
   - However, **depth 1 alone is not a closed separator:**
     - `sub2_at_2118` (`T^3(sub2)`, which fails 1 step later at `2119`) has ancestry depth $\ge 6$ along alternate parent branches.
     - Removing `(0, 0, odd, 0, 0)` (e.g. `(12, 11, 9, 2, 8, 0, ..., 0)` at width 50) yields depth $\ge 1$ while still becoming `Free` at offset 4.
     - On `C3..C5`, the single 8-digit integer `69220010` matches `anchor_prefix_family` (`(6, 10, ...) -> (13, 0, 5, 4, ...)`), `no_(0,0,odd,0,0)`, `mod 99 = 11` phase, and becomes `Free` in 2 steps (`130544513`, palindrome `445989544` at step 3) without any representative switch!
2. **The Real Obstruction (`1000206827388999999095750` at `t = 287..292` and `196` at `t = 2115..4025`):**
   - **100% 3-gram saturation & 97.48% 4-gram saturation of 196 (`t = 2115..4025`):** All `19/19` 1-grams, `361/361` 2-grams, and **`6,859/6,859` 3-grams** occur in the interior of 196 (`t = 2115..4025`), plus `127,042/130,321` 4-grams — including `63/63` 3-grams and `61/62` 4-grams of `delayed_t291`. Thus **no forbidden-factor SFT of order $\le 3$** can separate `{row(x_t) : t ≥ 2115}` from `Free`.
   - **Exact failure of `exc_u > 0` on real 196:** Although `exc_u ≥ 26` on `t = 2115..4025`, real 196 ITSELF hits `exc_u = 0` (`PalCarryGrowth`) at `t = 295, w = 130, k = 1` (carrying safely only via `u_{j-1} + u_j ≥ 10`).
   - **Exact collapse mechanism of `delayed_t291`:** At `t = 290` (`w = 131`, depth 290, 86 carries) → `t = 291` (69 carries, `max<10 = 3`), all 5 interior `9`s sit between `≥ 10` flanks (`f_j = b_j = 1`, giving `u_j = 0`) and every remaining high sum sits beside small neighbors so `u_{j-1} + u_j ≤ 9` everywhere, dropping to `0` carries at `t = 292` (`w = 132`, `mod 99 = 11`, no triple zeros, depth 292).
   - **All 10 tested regular CEGAR partitions (`P0..P4`, `C1..C5`) fail** in 2–3 steps (`B_k`-based partitions necessarily fail at step `k+1` whenever a delayed palindrome of exact delay `k+1` shares the anchor color), and direct real-196 cross-splices from `t = 1..34` give an explicit verified **Myhill–Nerode lower bound of $\ge 30$ states** for any regular `T`-invariant safe language containing `196`'s orbit from `t = 1`.
   - **Pumping corollary for regular invariants:** Any infinite regular `T`-invariant safe language $L$ containing $\{x_t : t \ge 2115\}$ must contain a shortest decimal Lychrel seed of width $\le |L|$ and an infinite pumped family $u v^k w$ ($k \ge 0$) of decimal Lychrel numbers.
   - **Backward `Bad` growth-code entropy:** Exact minimal DFAs over folded rows give `Bad_0` = 23 states ($\lambda_{\text{half}} = 12.4059$, collapsing in $u$-space to 10 states and $\lambda_u = 6.690745$, matching `6691/1000` in `Depth4EntropyBound.lean`), `Bad_1` = 88 states ($\lambda_{\text{half}} = 10.4066$), and `Pre1(Bad_0)` = 294 states ($\lambda_{\text{half}} = 12.3292$).

---

## 4. Exact Remaining Mathematical Gap

Every tested local, regular, modular, spectral, and finite-depth property of `row(x)` fails to separate `x_{2115}` from `delayed_t287`/`delayed_t291` or small delayed palindromes. Closing `avoidance_from_2115_via_code` (or equivalently `Closed I`) requires an invariant $I(t, x)$ that genuinely couples **unbounded global normalization history from $P_0(z) = 7 + 18z + 7z^2$** (or the late-depth ratio $t \ge 2W + 348$) to the simultaneous vanishing of an entire carry layer (`C_t(z) = 0`, which after growth forces `C_{t-1}` palindromic and $u_{j-1} + u_j \le 9$ everywhere, plus exact alternating-sum vanishing at odd width). No mechanism is currently known that enforces non-vanishing of every individual summand $E_t(z)$ in the global identity $7 + 18z + 7z^2 = \sum_{t \ge 0} E_t(z) / (2^{S_{t+1}}(1+z)^{G_{t+1}})$.
