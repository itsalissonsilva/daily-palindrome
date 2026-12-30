# Exact Entropy Bounds, Garden-of-Eden Factors, and Regular-Template Obstructions for Decimal 196

**Run:** `2026-12-15_2207_settle-196`\
**Status:** Decimal 196 remains **OPEN**; all Lean 4 theorems below are machine-checked (`0 sorry`, zero warnings, strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]` or `[propext, Quot.sound]`).

---

## 1. Universal No-9 Stay Parity & Zero-Depth Exponential Unreachability (`lean/NoNineStayParity.lean`)

Let $x > 0$ have decimal width $W = \operatorname{width}(x)$, symmetric pair-sum row $p_i = d_i(x) + d_{W-1-i}(x)$, and $y = T(x) = x + \operatorname{rev}_{10}(x)$ with row $q_i = d_i(y) + d_{W'-1-i}(y)$.

1. **Theorem 1 (`Continuum.NoNineStayParity.decimal_no_nine_even_stay_parity`)**:
   For **every** $x > 0$ of even width $W = 2m$ (even **outside** $F$!), if $y = T(x)$ stays at width $2m$ (`S`) and `row(y)` contains **no `9`** ($\forall i < 2m,\ q_i \ne 9$), then:
   - Exact shifted carry reflection holds: $c_{k+1} = c_{2m-k}$ for all $k < 2m$, and
   - The decimal half-sum is even: $\sum_{i=0}^{m-1} q_i \equiv 0 \pmod 2$.
   *(Proof idea: from $p_i + c_i = l_i + 10 c_{i+1}$ and $p_i + c_{2m-1-i} = h_i + 10 c_{2m-i}$, whenever $c_{i+1} \ne c_{2m-i}$ one gets $|(l_i - h_i) + 10(c_{i+1} - c_{2m-i})| \le 1$, forcing $\{l_i, h_i\} = \{0, 9\}$ and hence $q_i = l_i + h_i = 9$, contradiction! Thus $c_{i+1} = c_{2m-i}$, which implies $q_i \equiv c_i + c_{2m-1-i} \pmod 2$, telescoping across $i = 0, \dots, m-1$ to $c_0 + c_{2m} + 2 \sum_{i=1}^{m-1} c_i \equiv 0 \pmod 2$ since $c_0 = c_{2m} = 0$.)*
2. **Theorem 2 (`decimal_f8_odd_halfsum_forces_growth_and_quotient`)**:
   Every predecessor of an even-width `9`-free carry-free row $y \in F_{\le 8} = \{0..8\}^{2m}$ with odd half-sum **must grow** (`G`) and satisfy the nonnegative `GrowthCode` alternating quotient ($z_0 = 0,\ z_i + z_{i+1} = q_i$, in particular $q_0 \le q_1$).
3. **Theorem 3 (`decimal_f8_odd_halfsum_drop_unreachable`)**:
   **Zero-depth unreachability** ($\forall n > 0,\ \forall t \ge 1$) of the entire exponential family of even-width $F_{\le 8}$ rows with odd half-sum and $q_1 < q_0$ ($> 2 \cdot 9^{m-1}$ rows; independently verified 0 violations across $x \in 1..300,000$ in `evidence/f8_parity_depth0_audit.json`).
4. **Theorem 4 (`decimal_stay_into_F_forbidden_sums`)**:
   For **all** of $F = \{0..9\}^*$ (any width, either parity, **including `9`s**), if $x \xrightarrow{S} y \in F$, then **every** pair-sum column of $x$ lies in $\{0..4\} \cup \{9..14\}$ — the 8 pair-sums $\{5, 6, 7, 8, 15, 16, 17, 18\}$ are universally forbidden at every column (including the odd center).

---

## 2. Complete Minimal Forbidden Interior Factor Classification (`lean/GardenOfEdenFactor.lean`)

1. **Machine-Checked Lean 4 Theorems (`lean/GardenOfEdenFactor.lean`)**:
   - `Continuum.GardenOfEden.decimal_stay_forbids_00odd00`: No Stay (`S`) step into $F$ can produce `(0, 0, odd, 0, 0)` at any interior index $i$ ($i + 4 < W$).
   - `Continuum.GardenOfEden.decimal_growth_forbids_0nz0`: No Growth (`G`) step into $F$ can produce `(0, q, 0)` with $q > 0$ anywhere inside $F$ (1-line consequence of `GrowthCode`: $z_i + z_{i+1} = 0 \implies z_{i+1} = 0$, $z_{i+2} + z_{i+3} = 0 \implies z_{i+2} = 0$, hence $q_{i+1} = z_{i+1} + z_{i+2} = 0$).
   - `Continuum.GardenOfEden.decimal_F_forbids_00odd00`: **Universal Garden-of-Eden interior factor for ALL of $F$** — no $n > 0$ can ever produce `row(reverseAdd n) ∈ F` containing `(0, 0, odd, 0, 0)` at any interior index.
2. **Exhaustive Completeness (`experiments/find_minimal_forbidden_F_factors.py`, `experiments/depth4_forbidden_and_multigrowth_entropy.py`)**:
   - Across **all 111,110 interior words of length 1–5** over $\{0..9\}$:
     - For **Depth $\ge 1$ (`G ∪ S`)**: **0** forbidden factors of lengths 1–4; **exact 5** at length 5: `(0,0,1,0,0)`, `(0,0,3,0,0)`, `(0,0,5,0,0)`, `(0,0,7,0,0)`, `(0,0,9,0,0)`.
     - For **Depth $\ge 4$ (`G ∪ SG ∪ SSG ∪ SSSG`, covering 100% of possible `196` hits)**: `G` alone has 120 forbidden length-3 and 405 forbidden length-4 factors, while `SG`, `SSG`, `SSSG` individually each have **0** forbidden factors of length $\le 4$. Across their union `G ∪ SG ∪ SSG ∪ SSSG`, there are **still 0** minimal forbidden factors of lengths 1–4 and the **exact same 5** words `(0,0,odd,0,0)` at length 5!

---

## 3. Exact Terminal-$F$ Exponential Zero-Density (`lean/FZeroDensity.lean` & `lean/Depth4EntropyBound.lean`)

1. **Depth-$\ge 1$ Zero-Density for ALL of $F$ (`lean/FZeroDensity.lean`, 7 verified theorems, 17s)**:
   - **Growth (`G`, 10-state DFA)**: exact spectral radius $\lambda_G(F) = \frac{1}{2\sin(\pi/42)} \approx 6.69074500$; machine-checked Perron certificate proves
     $$1000^m \cdot \operatorname{count}_G(m) \le 6709 \cdot 6691^m \qquad (\forall m \in \mathbb{N}).$$
   - **Stay (`S`, 15-state subset-DFA of the 4-state carry automaton)**: exact spectral radius $\lambda_S(F) \approx 9.93720751 < 10$ (even with `9`s!); machine-checked Perron certificate proves
     $$10000^m \cdot \operatorname{count}_S(m) \le 106892 \cdot 99373^m \qquad (\forall m \in \mathbb{N}).$$
   - **Stay on $F_{\le 8}$**: exact spectral radius $\lambda_S(F_{\le 8}) \approx 8.75112023 < 9$; machine-checked bound $10000^m \cdot \operatorname{count}_{S,8}(m) \le 11297 \cdot 87512^m$.
   - **Combined Depth-$\ge 1$ Zero-Density (`decimal_depth1_F_zero_density`)**: every length-$m$ prefix of any carry-free `reverseAdd n` ($n > 0$) satisfies `isDepth1F w = true`, with
     $$10000^m \cdot \#\{w \in \{0..9\}^m : \operatorname{isDepth1F}(w)\} \le 113601 \cdot 99373^m = o(10000^m \cdot 10^m).$$
2. **Complete Depth-$\ge 4$ (`LYC-052`) Reduction Covering 100% of Possible `196` Hits (`lean/Depth4EntropyBound.lean`)**:
   - Bypassing the subset-DFA explosion of `SSG` (7,675 DFA states) and `SSSG` (>35,000 DFA states), the compact **GrowthCode + $k$-Stay Forward NFAs** have only $10, 48, 192, 768$ states with exact NFA spectral radii:
     - `G` (10 states): $\lambda = 6.690745$
     - `SG` (48 states, 40 reachable): $\lambda_{\text{NFA}} = 6.460256$
     - `SSG` (192 states, 146 reachable): $\lambda_{\text{NFA}} = 6.528753$
     - `SSSG` (768 states, 536 reachable): $\lambda_{\text{NFA}} = 6.515575$
   - All four satisfy the uniform Perron inequality with `6691 / 1000`, yielding an explicit finite cover `depth4Cover m` containing every length-$m$ prefix ($m < W$) of every depth-$\ge 4$ carry-free row (and every possible `196` palindrome hit via `Continuum.decimal_first_depth` + `decimal_late_growth`) with
     $$1000^m \cdot (\operatorname{depth4Cover}\ m).\operatorname{length} \le 8588 \cdot 6691^m.$$
   - Exact multi-growth prefix counts `N(1..7)` (`evidence/nfa_growthcode_and_multigrowth.json`) show rates remain exponential at 2–3 growths (`GG ~ 6.31`, `GSG ~ 6.28`, `GSSG ~ 6.21`, `GGG ~ 6.01`, `SGG ~ 5.51`).

---

## 4. Row-Space Large-Deviation Criticality of `Continuum.decimal_depth_suffices`

In `experiments/row_space_criticality_and_196_pref.py` (`evidence/row_space_criticality_and_196_pref.json`), replacing integer counts ($10^{\alpha W}$) with **exact folded row-space counts** ($\le 19^{\alpha W / 2} = 10^{0.639377 \alpha W}$) and incorporating the exact growth-rate large-deviation penalty $-2 I_{10}((1-\alpha)/2)$ (measured on 4,000–8,000 orbits: $\mu_g = 0.4128$, $\sigma^2_{\text{step}} = 0.0598$):
- The critical starting-width threshold for `First(n, 2W)` is **$\alpha_c \approx 0.19$** (matching the world-record delayed palindromes `seed_261` at $\alpha = 19/119 = 0.160$ and `seed_293` at $\alpha = 25/132 = 0.189$!).
- At $\alpha = 0.35$ ($g = 0.325$), `Continuum.decimal_depth_suffices`'s `exclude` hypothesis (`U <= W/2 - 86`, $\alpha \le 0.50$) remains **strongly supercritical** even in row-space: $E_{\max} = +0.0380 W$ (under i.i.d. $p_F = 0.55$) to $+0.0593 W$ (under empirical $p_{\text{eff}} = 0.6067$, corroborated by unbiased 15-step burn-in stationary measurement $p_{\text{eff}} \approx 0.60\text{--}0.62$ across even & odd widths in `evidence/stationary_pF_and_196_5000.json`).
- **Concrete Scale-Free Counterexample to `Continuum.decimal_depth_suffices` (`evidence/gsgsgsgs_1104_and_seed293_audit.json`, independently audited in `audit_all_discoveries.py`)**:
  The 33-digit integer $n = 329820030219081231189921920039813$ (`decimalOrbit seed_293 28`) satisfies **every scale-free clause** of `Continuum.decimal_depth_suffices`:
  - $w = 132$, $D = 2w = 264$, $\operatorname{width}(n) = 33 = 0.25 w \ll w/2$ ($4 \cdot 33 = 132 \le 2 \cdot 132 = 264$, slack 132),
  - Exact 196 `phase (9 + i) (decimalOrbit n i)` ($\equiv 7 \cdot 2^{9+i} \pmod 9$ and $11 \mid x_i$) for **all** $i = 0, \dots, 264$,
  - `First n 264` holds (first carry-free row at step 264, width 132; 132-digit palindrome at step 265).
  Thus no scale-free proof of `decimal_depth_suffices` (ignoring the finite $w \ge 882$ cutoff) can exist.
- Direct pre-$F$ obstruction audits on `196` ($t = 1..5000$, $W$ up to 2,088), `seed_261`, `seed_293`, and `seed_89` confirm all three delayed palindromes enter $F$ via `G` and remain indistinguishable from generic noise (`carry ≈ 0.495`, `dsum ≈ 4.50`, `forb_S ≈ 0.400`, `forb_G3 ≈ 0.585`) until 1–2 steps before collapse (`t^* - 2`), while `196` maintains mean carry-column fraction `0.4477` (`min` climbing from `0.100` to `0.399` over `t = 4501..5000`).

---

## 5. Multi-Base Periodic-Bulk & All-Length Self-Reproducing Template Obstructions (`lean/TemplateObstructions.lean`)

1. **Machine-Checked Lean 4 Non-Absorption & Bulk-Independent Outer-Cycle Exclusions (`lean/TemplateObstructions.lean`, 5 verified theorems, 54s, zero `sorry`, strictly `[propext, Classical.choice, Quot.sound]`)**:
   - `decimal_growth_zero_non_absorption` & `decimal_growth_eighteen_non_absorption`: under ANY growth step `x --G--> y`, if `row(x)[k] > 0` and `row(x)[k+1] = 0` then `row(y)[k+1] > 0` (and dually `< 18` followed by `18` yields `< 18`). Thus neither `0^k` nor `18^k` can ever absorb an outer defect under `G` (holds in every base $b \ge 2$).
   - `decimal_no_GGS_outer_cycle`: no positive integer $n > 0$ of any width can follow `GGS` and return to `row(T^3 n)[0] = row(n)[0]`.
   - `decimal_no_GS_outer_cycle` & `decimal_no_GSS_outer_cycle`: no positive integer $n > 0$ of width $W \ge 3$ can follow `GS` or `GSS` while preserving even its first **3** outer pair-sum columns (`i < 3`) — unconditionally ruling out Base-2/6/8-style `SG` and Base-4/11-style `SSG` self-reproducing outer templates in Base 10 for **any** bulk or interior whatsoever!
2. **Exact All-Length Alternating-$(b-1)^k$ Transducer Classification (`evidence/exact_transducer_bm1_lychrel.json`, `base10_transducer_exhaustive_L9.json`, `bidir_gsgsgsgs_result.json`, `base10_cycling_bulk_and_L10.json`)**:
   - **Control bases (rediscovered automatically over arbitrary prefix length $L \ge 1$)**:
     - Base 2: `SG` ($L = 2$); Base 3: `SSGGG` ($L = 7$); Base 4: `SSG` ($L = 2$); Base 6: `SG` ($L = 5$); Base 8: `SG` ($L = 3$), `SSSG` ($L = 2$); Base 11: `SSG` ($L = 5$, `[[3,9,15,14,4], ...]`); Base 16: `SSSSG` ($L = 2$); Base 17: `GSSSS` ($L = 11$) and `GGSSSS` ($L = 29$).
   - **Base 10**: **EXACTLY `0 / 123`** alternating-`9^k` outer cycles across **ALL 123 valid cyclic schedules of period $2 \le T \le 10$** over **ALL prefix lengths $L \in [1, \infty)$** (including bidirectional BFS closing `GSGSGSGS` at 244,784 forward states, depth 88). Also `0` hits on `[6]<->[12]` ($L=2,4,6$), `[2,4,8,16,14,10]` ($L=6$), and period-3 `avoids_F` bulks (`GGGS`, `GSGSSS`, `GGSGSSS`, `GGSSGSS`).
3. **Bulk-Independent Classification & Discovery of the Unique Base-10 `GSGSGSGS` Self-Reproducing Outer Subshift (`evidence/base10_bulk_independent_dag.json`, `evidence/base10_gsgsgsgs_cycles.json`, `evidence/gsgsgsgs_long_run_erosion.json`, `evidence/gsgsgsgs_1104_and_seed293_audit.json`)**:
   - Across **ALL 123** valid cyclic schedules of period $2 \le T \le 10$ in Base 10, **122 / 123** have **strictly acyclic finite DAG** forward outer transducers (`max_DAG_depth ≤ 16`) — ruling out ANY right-infinite self-reproducing outer half-row regardless of bulk!
   - The **sole** cyclic schedule at $2 \le T \le 10$ is **`GSGSGSGS`** (`T = 8`, `N = 244,784` reachable states), whose cyclic core decomposes into **exactly 3 non-trivial SCCs**:
     - Two isolated **20-cycles** (`len(A) = 39`, `len(B) = 20`, center erosion speed `0.211 cols/step`), and
     - One **1,104-node positive-entropy subshift of finite type** (`1,168` edges, `64` binary branching nodes, **exact girth = 48**, **exact spectral radius $\lambda = 1.05346786$**, topological entropy $h_{\text{top}} = 0.075146$ bits/col, `len(A) = 11`, center erosion speed `0.139 cols/step`).
   - Concrete decimal seeds built from `A0 + B0^k + rev(A0 + B0^k)` follow `GSGSGSGS...` (exact sharp $\alpha = 1/2$ growth rate!) for **2,400+ consecutive steps** without deviation (`W = 790 -> 1,990`), demonstrating both that Base 10 DOES possess uncountably many period-8 right-infinite self-reproducing outer half-rows AND that generic center boundaries erode them linearly at `0.139–0.212 cols/step`.
