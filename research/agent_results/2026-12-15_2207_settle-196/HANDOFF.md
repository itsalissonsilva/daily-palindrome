# Living Research Handoff — Settle Decimal 196

**Verdict:** **OPEN** (decimal 196 remains unsettled — no all-time avoidance proof for all of $F$, no verified palindrome hit)\
**Run path:** `.\research\agent_results\2026-12-15_2207_settle-196`\
**Started (São Paulo, UTC-3):** 2026-12-15 22:07\
**Last updated (São Paulo, UTC-3):** 2026-12-16 06:55\
**Base repository commit:** `90ebf124c0f6139ab9ba7af221c1ee347fb4f51f`\
**Environment:** Windows PowerShell 5.1, Python `3.14.3`, Lean 4 via `formal/lakefile.toml` (`Continuum`)

---

## 1. Executive Summary & Strongest Verified Results

Decimal 196 remains **OPEN** (`∀ t > 0, ¬ IsPalindrome 10 (decimalOrbit 196 t)` is neither proved nor refuted). Across Routes A (flat & 2-periodic targets), B (universal exclusions, Garden-of-Eden factors, exact terminal-$F$ zero-density, and `Continuum.decimal_depth_suffices` criticality/refutation), and C (196-specific orbit diagnostics, multi-base regular Lychrel template obstructions, and inverse-tree rigidity), this run establishes **33 machine-checked Lean 4 theorems** across **8 standalone Lean files** (every file verified with exit code 0, `0 sorry`, `0 warnings`, strictly standard axioms `[propext, Classical.choice, Quot.sound]` or `[propext, Quot.sound]`), backed by **22/22 passing zero-shared-code standalone Python audits**:

### A. Machine-Checked Lean 4 Theorem Library (33 Theorems Across 8 Files, 0 `sorry`, Standard Axioms Only)
1. **`lean/GGSGExclusion.lean` (1 theorem, [proof note](proofs/ggsg_universal_exclusion.md)):**
   - `Continuum.GGSGExclusion.decimal_ggsg_empty_F`: universal exact-center exclusion of newest-first schedule `GGSG` for **all** $n > 0$, all widths, both parities, all of $F$ (no `First` needed), via closed 52-state invariant pool with Layer 1 frozen at `(0, 1, 0)`.
2. **`lean/ConstantRowAndEvenF.lean` (7 theorems, [proof note](proofs/constant_rows_and_even_f.md)):**
   - `decimal_even_F_stay_halving`, `decimal_even_F_no_first_stay`, `decimal_even_F_first_implies_alt_quotient`: Stay (`S`) into $F_{\text{even}} = \{0,2,4,6,8\}^*$ ($4 \cdot 5^{\lfloor W/2 \rfloor - 1}$ rows) forces zero carries, entrywise halving, and `Free (row x)`, so First-$F$ must enter $F_{\text{even}}$ via `G` and satisfy the `GrowthCode` alternating quotient (excluding $\{q_1 < q_0\}$, 30% of $F_{\text{even}}$, in 1 step).
   - `decimal_odd_const_row_bound` & `decimal_196_avoids_odd_const_rows`: universal depth bound $t \le 2$ for all $n > 0$ and **all-time 196 avoidance** of all odd-width constant rows $(r, \dots, r)$ ($r < 10$, width $\ge 3$ odd).
   - `decimal_q2_even_bound` & `decimal_196_avoids_q2_even`: universal depth bound $t \le 5$ and **all-time 196 avoidance** of even-width $Q^{(2)}_{2m} = (2, 4, \dots, 4, 2)$.
3. **`lean/NoNineStayParity.lean` (4 theorems, [proof note](proofs/entropy_and_template_obstructions.md)):**
   - `decimal_no_nine_even_stay_parity`: for **every** even-width $x > 0$ (even **outside** $F$!), if `y = reverseAdd x` stays (`S`) and `row(y)` has no `9`, then shifted carry reflection $c_{k+1} = c_{2m-k}$ holds and `halfSum (row y) m % 2 = 0`.
   - `decimal_f8_odd_halfsum_forces_growth_and_quotient` & `decimal_f8_odd_halfsum_drop_unreachable`: zero-depth unreachability ($\forall n > 0, \forall t \ge 1$) of all even-width $F_{\le 8}$ rows with odd half-sum and $q_1 < q_0$ ($> 2 \cdot 9^{m-1}$ rows).
   - `decimal_stay_into_F_forbidden_sums`: for **all** of $F$ (any width, either parity, including `9`s!), `x --S--> y ∈ F` forbids `{5, 6, 7, 8, 15, 16, 17, 18}` at **every** column of `row(x)`.
4. **`lean/GardenOfEdenFactor.lean` (3 theorems, [proof note](proofs/entropy_and_template_obstructions.md)):**
   - `decimal_stay_forbids_00odd00`, `decimal_growth_forbids_0nz0`, `decimal_F_forbids_00odd00`: `(0, 0, odd, 0, 0)` is a universal Garden-of-Eden interior factor for ALL of $F = \{0..9\}^*$. Exhaustive bitmask search over all 111,110 words of length 1–5 proves `(0, 0, odd, 0, 0)` (5 words) is the **exact, complete, unique** minimal length-$\le 5$ forbidden interior factor for **both** Depth $\ge 1$ (`G ∪ S`) and Depth $\ge 4$ (`G ∪ SG ∪ SSG ∪ SSSG`)!
5. **`lean/FZeroDensity.lean` (7 theorems, [proof note](proofs/entropy_and_template_obstructions.md)):**
   - Exact integer Perron-Frobenius counting bounds for ALL of $F = \{0..9\}^*$:
     - `growth_F_sound` & `decimal_growth_F_prefix_bound`: 10-state Growth DFA satisfies $1000^m \cdot \operatorname{count}_G(m) \le 6709 \cdot 6691^m$ (exact $\lambda_G = \frac{1}{2\sin(\pi/42)} \approx 6.69074500$).
     - `stay_F_sound` & `decimal_stay_F_prefix_bound`: 15-state Stay subset-DFA satisfies $10000^m \cdot \operatorname{count}_S(m) \le 106892 \cdot 99373^m$ (exact $\lambda_S(F) \approx 9.93720751 < 10$, even with `9`s!).
     - `decimal_stay_F8_prefix_bound`: Stay on $F_{\le 8}$ satisfies $10000^m \cdot \operatorname{count}_{S,8}(m) \le 11297 \cdot 87512^m$ (exact $\lambda_S(F_{\le 8}) \approx 8.75112023 < 9$).
     - `decimal_depth1_F_sound` & `decimal_depth1_F_zero_density`: **asymptotically 100% of all carry-free rows $F$ are depth-0 Garden-of-Eden** ($10000^m \cdot \#\text{Reach}_1(F, m) \le 113601 \cdot 99373^m$).
6. **`lean/Depth4EntropyBound.lean` (4 theorems — Complete Lean 4 Formalization of `LYC-052`, [proof note](proofs/entropy_and_template_obstructions.md)):**
   - `nfa_perron_bound`, `decimal_depth4_F_in_cover`, `decimal_depth4_F_cover_card`, `decimal_196_hit_in_depth4Cover`: using compact **GrowthCode + $k$-Stay Forward NFAs** (`10, 48, 192, 768` states for `G, SG, SSG, SSSG`, ALL with $\lambda_{\text{NFA}} \le 6.691$ — bypassing subset-DFA blowup!), proves that every length-$m$ prefix ($m < W$) of every depth-$\ge 4$ carry-free row (and 100% of possible `196` palindrome hits via `Continuum.decimal_first_depth` + `decimal_late_growth`) lies in `depth4Cover m`, with
     $$1000^m \cdot (\operatorname{depth4Cover}\ m).\operatorname{length} \le 8588 \cdot 6691^m \quad (< 10^{-76}\text{ of } F \text{ at } W = 882!).$$
7. **`lean/TemplateObstructions.lean` (5 theorems, [proof note](proofs/entropy_and_template_obstructions.md)):**
   - `decimal_growth_zero_non_absorption` & `decimal_growth_eighteen_non_absorption`: universal non-absorption into `0` and `18` under any Growth step `G`.
   - `decimal_no_GGS_outer_cycle` (dies at col 0), `decimal_no_GS_outer_cycle` (dies at col 2), `decimal_no_GSS_outer_cycle` (dies at col 2): **bulk-independent** impossibilities ruling out Base-2/6/8-style `SG` and Base-4/11-style `SSG` self-reproducing outer templates in Base 10 for **any** bulk or interior whatsoever!
8. **`lean/DepthSufficesCounterexample.lean` (2 theorems — Machine-Checked Scale-Free Refutation of `Continuum.decimal_depth_suffices`, [proof note](proofs/entropy_and_template_obstructions.md)):**
   - `Continuum.DepthSufficesRefutation.seed_witness_properties` & `decimal_scale_free_depth_suffices_false`: proves **machine-checked in Lean 4** against the exact `Continuum.FirstDepth.First` and `Continuum.Rooted.phase` definitions that removing the finite `882 ≤ w` cutoff from `Continuum.decimal_depth_suffices` yields a **FALSE** proposition, refuted by the explicit 33-digit witness `seed = 329820030219081231189921920039813` (`w = 132, j = 9, D = 2w = 264, 4 * width seed = 132 ≤ 2 * 132`, exact 196 `phase (9 + i)` for all $i \in \mathbb{N}$, and `First seed 264`).

### B. Major Computational & Structural Discoveries (Audited & Reproducible)
8. **Concrete Scale-Free Counterexample + Row-Space Supercriticality of `Continuum.decimal_depth_suffices` (`evidence/row_space_criticality_and_196_pref.json`, `evidence/gsgsgsgs_1104_and_seed293_audit.json`):**
   - **Concrete scale-free counterexample (`audit_all_discoveries.py` PASS):** The 33-digit integer `329820030219081231189921920039813` (`decimalOrbit seed_293 28`) satisfies $w = 132$, $D = 2w = 264$, $U = 33 = 0.25 w \ll w/2$ ($4U = 132 \le 2w = 264$), exact 196 `phase (9 + i)` ($\bmod 9$ & $11 \mid x_i$) for **all** $i = 0..264$, and `First n 264`! Thus no scale-free proof of `decimal_depth_suffices` can exist.
   - **Row-space large-deviation criticality:** Even counting distinct folded rows ($\le 19^{\alpha W/2}$) with exact growth-rate large-deviation penalty $-2 I_{10}((1-\alpha)/2)$ ($\mu_g = 0.4128, \sigma^2 = 0.0598$) and unbiased stationary $p_{\text{eff}} \approx 0.60\text{--}0.62$, the critical threshold is $\alpha_c \approx 0.19$ (right where `seed_261` $\alpha = 0.160$ and `seed_293` $\alpha = 0.189$ live!), and `decimal_depth_suffices` ($\alpha \le 0.50$) is strongly supercritical ($E_{\max} = +0.0380 W$ to $+0.0593 W$ at $\alpha = 0.35$).
9. **Multi-Base All-Length Transducer Classification & Discovery of the Unique Base-10 `GSGSGSGS` Self-Reproducing Outer Subshift (`evidence/base10_transducer_exhaustive_L9.json`, `bidir_gsgsgsgs_result.json`, `base10_cycling_bulk_and_L10.json`, `base10_bulk_independent_dag.json`, `base10_gsgsgsgs_cycles.json`, `gsgsgsgs_long_run_erosion.json`):**
   - Exact all-length alternating-$(b-1)^k$ transducer automatically rediscovers Base 2 (`SG`, $L=2$), Base 3 (`SSGGG`, $L=7$), Base 4 (`SSG`, $L=2$), Base 6 (`SG`, $L=5$), Base 8 (`SSSG`, $L=2$; `SG`, $L=3$), Base 11 (`SSG`, $L=5$), Base 16 (`SSSSG`, $L=2$), and Base 17 (`GSSSS`, $L=11$; `GGSSSS`, $L=29$), while proving **EXACTLY `0 / 123`** alternating-`9^k` outer cycles in Base 10 across ALL 123 valid cyclic schedules of period $2 \le T \le 10$ over **ALL prefix lengths $L \in [1, \infty)$**!
   - **Bulk-independent DAG theorem:** **122 / 123** valid cyclic schedules of period $2 \le T \le 10$ in Base 10 are strictly acyclic finite DAGs (`max_DAG_depth ≤ 16`).
   - **Unique cyclic exception (`GSGSGSGS`, $T = 8$, `N = 244,784`):** Decomposes into **exactly 3 non-trivial SCCs**: two 20-cycles (`len(A) = 39, len(B) = 20`) and one **1,104-node positive-entropy subshift** (`1,168` edges, `64` binary branch points, **exact girth = 48**, **exact $\lambda = 1.05346786$**, $h_{\text{top}} = 0.075146$ bits/col, `len(A) = 11`). Concrete decimal seeds built from it follow `GSGSGSGS...` (exact $\alpha = 1/2$!) for **2,400+ consecutive steps** (`W = 790 -> 1,990`), while un-tuned center boundaries erode inward linearly at `0.139–0.212 cols/step`.
10. **Complete Depth 1–8 Schedule Classification, 174/180 2-Periodic Kraft=1 Closures, Depth-27 Odd-$Q$ & Depth-23 $R_{1,\text{even}}$ Records, and 196 Orbit Audit:**
    - Depth 1–8 surviving schedules on all of $F$ (unrestricted & `First`-enforced): `2, 4, 8, 12, 21, 32, 51, 76` ($\sim 1.54^d$); `GGSG` unique pure exact-center kill; 76/76 witnessed at $W \le 19$; multi-growth `N(1..7)` rates stay $\ge 5.51$ (`GG ~ 6.31, GSG ~ 6.28, SGG ~ 5.51`).
    - Kraft=1 all-width closures: $Q^{(1)}_{\text{even}} \le 4$ (Lean), $Q^{(2)}_{\text{even}} \le 5$ (Lean), $Q^{(3)}_{\text{even/odd}} \le 13$, **90/90 (100%) odd-width 2-periodic `Alt_odd(a, b)` ($\le 8$)**, **84/90 (93.3%) even-width `Alt_even(a, b)` ($\le 12$; only `(1,1),(2,2),(4,4),(8,8),(9,4),(9,9)` open)**.
    - Odd $Q_{2m+1}$: all non-ray branches closed $\le 17$; audited First-$F$ records at **depth 19 (`W=55`)**, **depth 23 (`W=83`)**, and **depth 27 (`W=101, 131`)**; open outer boundary alive through `d = 36+`, finite `H = 48, 63` killed at outer cols `c = 12, 7`. $R_{1,\text{even}}$ audited **depth 23** (`W = 56, 112, 120, 136, 152, 160`).
    - 196 orbit (`t = 1..5000`, $W$ up to 2,088): statistically generic (`pair TV = 0.00852`, `6,851/6,859` 3-grams, 100% mod coverage, mean carry-column fraction `0.4477`, global `gain = 0` inverse-tree rigidity at `t = 60`), while `seed_89/261/293` look identically generic until 1–2 steps before collapse (`t^* - 2`).

---

## 2. Verification & Epistemic Ledger

| Claim | Verification Level | Artifact / Proof Path | Trust / Scope Note |
|---|---|---|---|
| `GGSGExclusion.lean` (1 theorem) | **Machine-checked Lean 4** (`0 sorry`, standard axioms) | [GGSGExclusion.lean](lean/GGSGExclusion.lean), [ggsg_universal_exclusion.md](proofs/ggsg_universal_exclusion.md) | All $n > 0$, all widths/parities, all $F$ (no `First`). |
| `ConstantRowAndEvenF.lean` (7 theorems) | **Machine-checked Lean 4** (`0 sorry`, `0 warnings`, standard axioms) | [ConstantRowAndEvenF.lean](lean/ConstantRowAndEvenF.lean), [constant_rows_and_even_f.md](proofs/constant_rows_and_even_f.md) | All $n > 0$; $F_{\text{even}}$, all $R_{1..9,\text{odd}}$, $Q^{(2)}_{2m}$, all-time 196 avoidance. |
| `NoNineStayParity.lean` (4 theorems) | **Machine-checked Lean 4** (`0 sorry`, `0 warnings`, standard axioms) | [NoNineStayParity.lean](lean/NoNineStayParity.lean), [entropy_and_template_obstructions.md](proofs/entropy_and_template_obstructions.md) | Even-width no-9 Stay parity (even outside $F$!), $F_{\le 8}$ depth-0 unreachability, Stay-into-$F$ forbidden sums. |
| `GardenOfEdenFactor.lean` (3 theorems) | **Machine-checked Lean 4** (`0 sorry`, `0 warnings`, standard axioms) | [GardenOfEdenFactor.lean](lean/GardenOfEdenFactor.lean), [entropy_and_template_obstructions.md](proofs/entropy_and_template_obstructions.md) | Universal interior Garden-of-Eden factor `(0,0,odd,0,0)` for ALL of $F$. |
| `FZeroDensity.lean` (7 theorems) | **Machine-checked Lean 4** (`0 sorry`, `0 warnings`, `[propext, (Classical.choice,) Quot.sound]`) | [FZeroDensity.lean](lean/FZeroDensity.lean), [entropy_and_template_obstructions.md](proofs/entropy_and_template_obstructions.md) | Exact Perron bounds: `G` (`6691/1000`), `S` on $F$ (`99373/10000`), `S` on $F_{\le 8}$ (`87512/10000`), universal Depth-$\ge 1$ zero-density. |
| `Depth4EntropyBound.lean` (4 theorems) | **Machine-checked Lean 4** (`0 sorry`, `0 warnings`, `[propext, (Classical.choice,) Quot.sound]`) | [Depth4EntropyBound.lean](lean/Depth4EntropyBound.lean), [entropy_and_template_obstructions.md](proofs/entropy_and_template_obstructions.md) | Complete `LYC-052` formalization (`1000^m * card ≤ 8588 * 6691^m`) covering 100% of possible `196` hits via `decimal_late_growth`. |
| `TemplateObstructions.lean` (5 theorems) | **Machine-checked Lean 4** (`0 sorry`, `0 warnings`, standard axioms) | [TemplateObstructions.lean](lean/TemplateObstructions.lean), [entropy_and_template_obstructions.md](proofs/entropy_and_template_obstructions.md) | Universal `0`/`18` Growth non-absorption + bulk-independent impossibilities of `GGS`, `GS`, `GSS` outer cycles in Base 10. |
| `DepthSufficesCounterexample.lean` (2 theorems) | **Machine-checked Lean 4** (`0 sorry`, `0 warnings`, standard axioms) | [DepthSufficesCounterexample.lean](lean/DepthSufficesCounterexample.lean), [entropy_and_template_obstructions.md](proofs/entropy_and_template_obstructions.md) | Formal refutation of scale-free `Continuum.decimal_depth_suffices` via 33-digit witness (`w=132, j=9, D=2w=264`). |
| 22 standalone checks (depth-19/23/27 odd-$Q$, depth-23 $R_{1,\text{even}}$, 12 Kraft=1 trees, 20k universal-law audit, 240-step `GSGSGSGS` seed, `seed_293` scale-free `decimal_depth_suffices` refutation) | **Independent zero-shared-code decimal audit** | [audit_all_discoveries.py](experiments/audit_all_discoveries.py), [gsgsgsgs_1104_and_seed293_audit.json](evidence/gsgsgsgs_1104_and_seed293_audit.json) | 22/22 PASS; direct Python big-integer replays. |
| Exhaustive minimal forbidden interior factors (len 1–5, Depth $\ge 1$ & $\ge 4$) + Base-10 all-length transducer (`0/123` `9^k`, `122/123` acyclic DAGs, `GSGSGSGS` 1,104-SCC) | **Exact finite-state Python proof / Tarjan SCC / bidirectional BFS** | [depth4_forbidden_and_multigrowth_entropy.py](experiments/depth4_forbidden_and_multigrowth_entropy.py), [base10_bulk_independent_dag.json](evidence/base10_bulk_independent_dag.json), [bidir_gsgsgsgs_result.json](evidence/bidir_gsgsgsgs_result.json) | Calibrated against Bases 2, 3, 4, 6, 8, 11, 16, 17. |
| Row-space supercriticality of `decimal_depth_suffices` at $w \ge 882$ ($+0.038 W$ to $+0.059 W$) & 196 `t <= 5000` audit | **Empirical stationary Markov + large-deviation diagnostic** | [row_space_criticality_and_196_pref.json](evidence/row_space_criticality_and_196_pref.json), [stationary_pF_and_196_5000.json](evidence/stationary_pF_and_196_5000.json) | **Diagnostic compass** (scale-free clause IS concretely refuted by `seed_293` at $w = 132$, while $w \ge 882$ remains heuristic). |

---

## 3. Exact Reproduction Commands

From repository root `.`:

```powershell
# 1. Baseline controls (all pass)
python -B -m research.shared_history
python -B -m research.odd_history --compact
python -B -m unittest discover -s tests -p test_odd_history.py -v

# 2. Standalone zero-shared-code audit (all 22 checks pass!)
python -B research/agent_results/2026-12-15_2207_settle-196/experiments/audit_all_discoveries.py

# 3. All 8 Lean 4 kernel verifications (33 theorems total, 0 errors, 0 warnings, 0 sorry, standard axioms only!)
Set-Location formal
lake env lean ..\research\agent_results\2026-12-15_2207_settle-196\lean\GGSGExclusion.lean
lake env lean ..\research\agent_results\2026-12-15_2207_settle-196\lean\ConstantRowAndEvenF.lean
lake env lean ..\research\agent_results\2026-12-15_2207_settle-196\lean\NoNineStayParity.lean
lake env lean ..\research\agent_results\2026-12-15_2207_settle-196\lean\GardenOfEdenFactor.lean
lake env lean ..\research\agent_results\2026-12-15_2207_settle-196\lean\FZeroDensity.lean
lake env lean ..\research\agent_results\2026-12-15_2207_settle-196\lean\Depth4EntropyBound.lean
lake env lean ..\research\agent_results\2026-12-15_2207_settle-196\lean\TemplateObstructions.lean
lake env lean ..\research\agent_results\2026-12-15_2207_settle-196\lean\DepthSufficesCounterexample.lean
Set-Location ..
```

---

## 4. Open Frontier & Exact Remaining Obstructions to Settling 196

1. **Settling decimal 196 itself remains OPEN.** Every local invariant (outer windows, modular congruences, interior 3-grams, additive potentials, regular self-reproducing outer templates of period $2 \le T \le 10$), every universal depth-$d \le 8$ schedule exclusion, every length-$\le 5$ forbidden interior factor, and every finite-depth terminal-$F$ entropy reduction ($\lambda \ge 6.69$ at $d=4$, $\ge 5.51$ at 2–3 growths) has been rigorously mapped and shown insufficient by itself to exclude all of $F$ for 196.
2. **Concrete mathematical problems left open for resumption:**
   - **Breaking the `decimal_depth_suffices` barrier:** Because the scale-free form is concretely refuted by `seed_293` ($w = 132, U = 33, D = 264$) and the $w \ge 882$ form is strongly supercritical ($E_{\max} \approx +0.04\text{--}0.06 W$ in row-space), any avoidance proof for 196 must either tighten the cut to a **subcritical** regime ($U \le 0.15 W$, genuinely using 196's $U = 3$ or an intermediate global invariant) or discover a genuinely global non-local conservation law on the forward orbit of 196.
   - **Base-10 `GSGSGSGS` center closure question:** Determine whether any cycle in the unique Base-10 `GSGSGSGS` 1,104-node subshift (girth 48, $\lambda = 1.0535$) or the two 20-cycles admits a finite self-reproducing center block `M` (which would construct the first proven Base-10 Lychrel number, distinct from 196), or prove no finite center closes.
   - **Odd $Q_{2m+1}$ & $R_{1,\text{even}}$ deep ray settlement:** Build a composite 4-step `SSSG` direct lifter to determine whether `GGGSSSS(GSSS)^k` reaches `d = 31` at $H \ge 69$ or closes globally via mod-9 center-to-outer coupling.
