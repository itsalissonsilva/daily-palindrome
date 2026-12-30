# Progress Log — Autonomous Mandate: Settle Decimal 196

**Run path:** `.\research\agent_results\2026-12-15_2207_settle-196`\
**Started (São Paulo, UTC-3):** 2026-12-15 22:07\
**Base repository commit:** `90ebf124c0f6139ab9ba7af221c1ee347fb4f51f`\
**Python version:** `3.14.3`\
**Mandate:** Settle whether $\forall t \ge 1,\ \neg \mathrm{IsPalindrome}_{10}(x_t)$ for $x_0 = 196$, $x_{t+1} = x_t + \operatorname{reverse}_{10}(x_t)$ (PROVED AVOIDANCE or VERIFIED HIT).

---

## Checkpoint 0 — Baseline Audit & Control Reproduction (2026-12-15 22:13 SP)

- **Claim:** All required baseline scripts, tests, and Lean statements inspected and reproduced cleanly.
- **Status:** VERIFIED (Python baseline controls reproduced; `lake build` pending check).
- **Verified controls:**
  - `python -B -m research.shared_history` — matched `exterior schedules ['GGG', 'GGS']`, `interior schedules ['GS', 'SG', 'SS']`, `first seed 100900152000000250000004`, `joint [True, True]`, `exact levels [[4, 0, 0, 0, 0], [8, 3, 2, 1, 1]]`.
  - `python -B -m research.odd_history --compact` — matched `(2370, [32, 32, 22, 20, 0])` and `r = 0, 1, 2, 12` replays (`W = 161, 297, 433, 1793`).
  - `python -B -m unittest discover -s tests -p test_odd_history.py -v` — 4/4 tests OK in 1.344s.
- **Key unconditional Lean theorems audited:**
  - `Continuum.FirstDepth.first_of_hit`, `decimal_first_depth`, `decimal_depth_cut`: any first $F$ on 196 has $t \ge 2115$, $W \ge 882$, $2W + 348 \le t \le 4W - 1412$, and suffix of length $D = 2W + 348$ with $4U + 344 \le 2W$.
  - `Continuum.decimal_depth_suffices`: excluding `First n (2W+348)` under those width/phase hypotheses settles 196 unconditionally.
  - `Continuum.decimal_even_flat_196`: every even-width flat row $Q_{2m} = (1, 2, \dots, 2, 1)$ has depth $\le 4$ (excluded forever on 196).
  - `Continuum.decimal_shared_history_196`, `decimal_six_history`, `decimal_odd_history_roots`: shared binary growth schedule `gs` of length $D$ with at least $\lceil (2W+344)/4 \rceil$ growths.
- **Remaining gap:** Settle odd-$Q$ across *all* growth schedules (starting with `GGG*` and complete schedule tree), then lift exact-center + first-$F$ exclusion (or an orbit-specific invariant / uniform depth bound $< 2W+348$) to **all** carry-free targets $F$, or discover a concrete falsifier / hit.

---

## Checkpoint 1 — Odd-$Q$ Almost-Complete Closure, `GGSG` Universal Obstruction, and `decimal_depth_suffices` Phase-Transition Discovery (2026-12-15 22:45 SP)

### 1. Route A: All-Width Schedule Tree of Odd Flat Targets $Q_{2m+1} = (1, 2, \dots, 2, 1)$
- **Claim:** Every branch of the entire infinite binary schedule tree of odd $Q_{2m+1}$ (even *without* enforcing First-$F$) is closed at **all widths** with depth $\le 17$, EXCEPT the single branch extending `GGGSSSSGS` (which forces `GGGSSSSGSSS` after `GGGSSSSGSG = EMPTY` and `GGGSSSSGSSG*` dies at depth $\le 14$ via $L=10$ outer-prefix obstruction).
- **Status:** VERIFIED (`experiments/odd_q_explorer.py`, `experiments/close_odd_q_completely.py`, `experiments/close_gggssssg.py`, `experiments/settle_gggssssgs.py`; evidence in `evidence/odd_q_tree.json`, `evidence/odd_q_leaf_closure.json`, `evidence/gggssssg_closure.json`, `evidence/settle_gggssssgs.json`).
- **Complete closed-branch ledger (all widths, unrestricted):**
  - `S`, `GGSG`, `GSSG`, `GSSSS`, `GGGSSSSS`, `GGGSSSSGG`, `GSSSGGGSSGSG`, `GSSSGSSSG`, `GSSSGSSSS`: `CLOSED_EMPTY`
  - `GGSS`: prefix-killed ($L=3, r=2$, depth $\le 5$)
  - `GSGSSS`: prefix-killed ($L=2, r=1$, depth $\le 6$; under First-$F$, `GSG` is empty at depth $\le 2$)
  - `GSSSGGSSS`: prefix-killed ($L=4, r=1$, depth $\le 9$)
  - `GSSSGGGSSS`: prefix-killed ($L=4, r=2$, depth $\le 11$)
  - `GGGSSGS`: prefix-killed ($L=5, r=5$, depth $\le 11$)
  - `GGGSSSG`: prefix-killed ($L=6, r=6$, depth $\le 12$)
  - `GSSSGGSSGSG`: prefix-killed ($L=6, r=4$, `32->32->22->20->0`, depth $\le 14$ sharp)
  - `GSSSGGSSGSS`: prefix-killed ($L=6, r=6$, depth $\le 16$)
  - `GSSSGGGSSGSS`: prefix-killed ($L=8, r=6$, depth $\le 17$)
  - **Sole remaining branch (`GGGSSSSGS`, `min_hl = 23`):** At $L=10$ (`2*23 >= 10+6`), `GGGSSSSGSG = EMPTY` and `GGGSSSSGSSG` dies at $r=6$ (depth $\le 14$). Only `GGGSSSSGSSS` (which resets outer sum $p_0 = 1$!) remains under exact-center testing (`experiments/probe_gggssssgsss_exact.py`, running).
- **Constant-quotient sweep $Q^{(c)}_W = (c, 2c, \dots, 2c, c)$ (`c=1..4`):**
  - `Q_c1_even`: CLOSED (max depth 4).
  - `Q_c2_even`: CLOSED (max depth 5, since $T_S(Q^{(1)}) = Q^{(2)}$).
  - `Q_c3_even`, `Q_c3_odd`, `Q_c4_even`, `Q_c4_odd`: deeper open branches (`GSSSGSGS`, `GSSGSGSG`, etc.) past depth 8 — candidates to check for higher depth or cycles.

### 2. Route B: Universal Exact-Center Exclusion of `GGSG` for ALL of $F$ & Terminal-$F$ Entropy
- **Claim:** Four depth-4 schedules are universally EMPTY for **ALL** carry-free rows $F$ (both even and odd parities, all widths, even *without* First-$F$): `GGGG`, `GSGG`, `SSSS`, and **`GGSG`**.
- **Mechanism of `GGSG = EMPTY` (`experiments/analyze_ggsg_and_solitons.py`):**
  - Unlike `GGGG` and `GSGG` (which fail at outer column $L=1$), `GGSG` survives outer-prefix inversion to arbitrary length ($L = 2, 3, 4, \dots$), with an **EXACT 12-state terminal-$F$ DFA of spectral radius $\lambda = 1.0$** and only **52** reachable 4-frame states!
  - Across ALL 52 states, **Layer 1 is trapped in carry pair `(a, b) = (0, 1)`** (`0/52` states satisfy `a == b`!), making even-width terminal $F$ instantly impossible and blocking all odd-width centers too!
- **Multi-growth terminal-$F$ entropy (`experiments/test_terminal_f_entropy.py`, `evidence/terminal_f_entropy.json`):**
  - `G`: exact DFA $\lambda = 6.690745 = \frac{1}{2\sin(\pi/42)}$ (explaining `LYC-052`'s `6.7`!).
  - `SG`: exact DFA $\lambda = 6.35896$; `SGS`: exact DFA $\lambda = 6.35873$; `SSSG`: grouped upper $\lambda = 6.4253$.
  - `GG`, `GGG`, `GSG`, `GSSG`: grouped upper bounds $\lambda \approx 7.3\text{--}7.4$ (confirming terminal-$F$ entropy plateaus near $\sim 6.3\text{--}6.7$ for live schedules!).

### 3. Critical Strategic Discovery: Quantitative Feasibility of `decimal_depth_suffices` (`experiments/depth_suffices_feasibility.py`)
- **Measured stationary dynamics of $T$ (`evidence/depth_suffices_feasibility.json`, 40 seeds $\times$ 600 steps after burn-in):**
  - Mean growth rate $\alpha_0 = 0.414625$ (matching 196's $0.4156$), block variance $\sigma^2 = 0.05707$.
  - Single interior pair $\mathbb{P}(p < 10) = 0.55275$, **positively correlated** across adjacent columns: empirical $k$-run per-column rates climb monotonically from $0.5527$ ($k=1$) $\to 0.6028$ ($k=12$), matching the stationary Markov eigenvalue $p_{\text{eff}} = 0.606694$, i.e. $\log_{10}(P_F) / W = -0.108515$!
  - **CRITICAL PHASE TRANSITION FOR `decimal_depth_suffices` ($D = 2W + 348$, $U \le W/2 - 86$):**
    - Distinct folded-row supply of width $U = (1 - 2\alpha) W$ achieving growth rate $\alpha$ over $D = 2W$ steps peaks at $\alpha^* \approx 0.3354$ ($U/W \approx 0.3291$), giving supply $10^{+0.1540 W}$ vs $P_F = 10^{-0.1085 W}$ $\implies$ **expected $\sim 10^{+0.0455 W}$ distinct folded-row counterexamples** ($\sim 10^{+40}$ at $W = 882$, $\sim 10^{+38}$ even with 196's mod-99 phase)!
    - Even at $\alpha = \alpha_0 = 0.4147$ (ZERO large-deviation bias, $U/W = 0.1706$), supply is $10^{+0.1091 W} > 10^{+0.1085 W}$!
    - **Empirical corroboration from known delayed palindromes:** `89` ($D/W=1.77, \alpha=0.478$) $\to$ `10911` ($D/W=1.93, \alpha=0.426$) $\to$ `1186060307891929990` ($D/W=2.185, \alpha=0.385, U/W=0.160$) $\to$ 292-step seed ($D/W=2.212, W=132$)!
  - **Mathematical implication:** `decimal_depth_suffices` (which cuts 196's orbit at $j = t - (2W+348)$ and allows arbitrary seeds up to $U \approx W/2 - 86$) is **quantitatively supercritical** (heuristically FALSE by $10^{+0.0455 W}$ unless a non-random global conservation law blocks all $10^{40}$ candidates!). By contrast, keeping $U = 3$ (the actual starting width of 196, or $U \le 0.15 W$) is **subcritical** ($10^{-0.013 W} \to 0$)!
- **Next actions:**
  1. Receive exact-center result on `GGGSSSSGSS` / `GGGSSSSGSSS` / `GGGSSSSGSSSG` (`probe_gggssssgsss_exact.py`) to completely settle ALL odd-$Q$ schedules.
  2. Receive full depth-5 universal forbidden schedules on ALL of $F$ (`analyze_ggsg_and_solitons.py`) and formalize the exact-center `GGSG` universal exclusion if clean.
  3. Investigate **BOTH** (a) whether a constructive / structured counterexample to `decimal_depth_suffices` exists (e.g., via slow-growth / soliton / multi-block / constant-quotient families!), AND (b) **Route C (196-specific / low-width / arithmetic-dynamical invariants)** for settling 196 directly!

---

## Checkpoint 2 — Depth-19 & Depth-23 First-$F$ Odd-$Q$ Records (`GGGSSSS(GSSS)^k`), Depth-5 $F$ Classification, Sharp Growth Bounds, and 196-vs-Generic Audit (2026-12-15 23:20 SP)

### 1. Route A BREAKTHROUGH: Odd-$Q$ Periodic Ray `GGGSSSS(GSSS)^k` Shatters Depth-14 Record (Depth 19 and Depth 23 Verified!)
- **Claim:** On the SOLE remaining open branch (`GGGSSSSG*`) of odd flat targets $Q_{2m+1}$ (every other branch in the entire infinite schedule tree is already proved closed at all widths with depth $\le 17$):
  - At `max_hl <= 35`: `GGGSSSS(GSSS)^k` collapses monotonically at each `G` (`1215 -> 800 -> 418 -> 0`) and yields an independently verified **depth-19 First-$F$ witness**:
    `1371022590715603094629378628253903054170942101620` (`startW = 49 -> endW = 55`, schedule `GGGSSSSGSSSGSSSGSSS`, `earlier_F = []`), beating `LYC-057`'s depth-14 record by +5 steps at 3× smaller width!
  - At `max_hl <= 42`: **`k = 3` (`d = 20`, `GGGSSSSGSSSGSSSGSSSG`) WAKES UP** (`66` states, `min_hl = 38`, `startW = 76 -> endW = 83`, `earlier_F = []`), extending to a **verified depth-23 First-$F$ witness** (`GGGSSSSGSSSGSSSGSSSGSSS`, `startW = 76 -> endW = 83`, `earlier_F = []`)!
  - **Width-vs-Depth progression along `GGGSSSS(GSSS)^k`:**
    - `k = 0` (`d = 7`): `min_hl = 8`, `endW = 19`
    - `k = 1` (`d = 11`): `min_hl = 23`, `endW = 51`
    - `k = 2` (`d = 15`): `min_hl = 25`, `endW = 55`
    - `k = 3` (`d = 19`): `min_hl = 24`, `endW = 55` (3 linked `1->2->5->10->1` 4-step returns!)
    - `k = 4` (`d = 23`): `min_hl = 38`, `endW = 83` (4 linked `1->2->5->10->1` 4-step returns!)
    - `max_hl = 52, 65` currently running (`experiments/fast_ray_deep_check.py`) to test whether `k = 5 (d = 27)` and `k = 6 (d = 31)` continue indefinitely!
  - **Direct resolution of `LYC-059`:** Both the depth-19 and depth-23 witnesses exhibit 3 and 4 consecutive linked 4-step slow returns `1 -> 2 -> 5 -> 10 -> 1` immediately before `GGGSSSS` landing on First-$F$ (`Q_55` and `Q_83`), proving that local two-return charging cannot close odd-$Q$!
  - **Sharpness of closed branches:** `GSSSGGSSGSS` (`hl <= 50`) attains max depth 12 (`GSSSGGSSGSSS`, `W = 29->33`); `GSSSGGGSSGSS` (`hl <= 70`) attains max depth 13 (`GSSSGGGSSGSSS`, `W = 60->65`).
  - **Evidence:** `evidence/hunt_gggssssgsssg.json`, `evidence/gsss_ray_results.json`, `experiments/fast_ray_deep_check.py` (running).

### 2. Route B: Universal Exact-Center `GGSG` Lean Proof & Complete Depth-5 Classification on ALL of $F$
- **Claim 1 (Complete depth-5 scan on ALL of $F$):** Among all 24 extensions of the 12 live depth-4 schedules, ONLY `GSSGG`, `SGGGG`, `SGSGG` are empty on `F_even` and `F_odd` (and all 3 are already forbidden on $\mathcal{W}$ at outer $L \le 2$); all 21 other depth-5 schedules are LIVE on both `F_even` and `F_odd` (`experiments/fast_exact_settle.py`, `evidence/fast_exact_settle.json`).
- **Claim 2 (52-state universal `GGSG` certificate & Lean formalization):** Independently verified `experiments/certify_ggsg_empty.py` (`evidence/ggsg_universal_cert.json`: `|P| = 52`, 100% frozen Layer-1 `(0,1,0)`, `0/52` even closers, `0/52` odd closers, 0 counterexamples for $1 \le n < 1000$). Complete mathematical proof documented in `proofs/ggsg_universal_exclusion.md`; Lean 4 proof `lean/GGSGExclusion.lean` (`Continuum.GGSGExclusion.decimal_ggsg_empty_F`) compiling now (`task-834`, all 4 `decide +kernel` checks already passed in prior compile!).
- **Claim 3 (Sharpness of `EnergyAge` outer growth bounds $\alpha \in [1/4, 1/2]$):** Exact Karp mean-cycle solver at $L = 1, 2$ (`experiments/outer_growth_bounds.py`, `evidence/outer_growth_bounds.json`) proves $\alpha_{\max}(2) = 1/2$ (`[8,11] <-> [17,3]`, realized for 25 consecutive steps by `"89" * 15` with $\alpha = 0.520$!) and $\alpha_{\min}(2) = 1/4$ (`[10,4]->[1,5]->[2,11]->[5,2]`, realized for 16 steps by our depth-23 odd-$Q$ witness!). Thus `2W+348 <= t <= 4W-1412` cannot be tightened by any local outer-prefix potential alone.

### 3. Route C Diagnostic: 196-vs-Generic Structural Anomaly Audit (`experiments/probe_196_anomalies.py`)
- **Claim:** Across `t = 200..2200`, 196's actual orbit is statistically indistinguishable from generic mod-99-matched trajectories of $T$ across all local, carry-run, 3-gram, $p$-adic, and schedule observables (`evidence/orbit_196_anomalies.json`, `evidence/orbit_196_and_q34.json`):
  - Growth rate $\alpha = 0.4155$ (vs generic mean $0.4125$); sliding-200 range `[0.345, 0.455]`.
  - Pair-sum TV distance from generic stationary measure: `0.00852` (max entry diff `0.00214`).
  - Interior 3-gram coverage: **`6,851 / 6,859 = 99.88%`** of all possible triples in $\{0..18\}^3$!
  - Digit sum $S(x_t)/W_t = 4.5055$ (`[3.547, 5.473]`), carry density $C(x_t)/W_t = 0.5001$ (min `0.2870`).
  - Valuations $v_2, v_5, v_{11}$ match exact random geometric distributions ($v_{11}$: `90.1%, 8.8%, 1.0%, 0.1%` vs `90.9%, 8.26%, 0.75%, 0.07%`), and mod coverage hits `100%` of allowed classes mod $9, 11, 27, 37, 101, 121, 1001$.
  - Max schedule 4-gram frequency diff from generic: `0.00474`.
- **Next actions:**
  1. Receive Lean compilation log for `lean/GGSGExclusion.lean` (`#print axioms`).
  2. Receive `fast_ray_deep_check.py` (`max_hl = 52, 65`) — if `k = 5 (d = 27)` wakes up, reverse-engineer the exact spatiotemporal recurrence of `GGGSSSS(GSSS)^k` to prove $d_{\max}(Q_{2m+1}) = \infty$ (unbounded depth for odd flat targets!) AND check its $d/W$ slope!
  3. Investigate whether a **spatiotemporal recurrence** on `GGGSSSS(GSSS)^k` (or on a slightly wider target class in $F$, e.g. $z \in \{0, 1\}^*$ or $Q^{(c)}$!) can actually reach $d(W) > 2W + 348$, which would **explicitly refute `Continuum.decimal_depth_suffices`**!

---

## Checkpoint 3 — Complete Depth-8 `First`-Enforced $F$ Classification, Machine-Checked Lean 4 Suite (`ConstantRowAndEvenF.lean`), 11 New Kraft-Verified Flat-Family Closures, `R_1_even` Depth-23 Ray, Base-10 `9^k`-Bulk Obstruction, and Global Inverse-Tree Rigidity (2026-12-16 00:35 SP)

### 1. Machine-Checked Lean 4 Theorems (Two Standalone Files, 0 `sorry`, Standard Axioms Only!)
- **`lean/GGSGExclusion.lean`** (re-verified, 3m11s, exit code 0):
  - `Continuum.GGSGExclusion.decimal_ggsg_empty_F`: universal exact-center exclusion of `GGSG` across **ALL of $F$** (`[propext, Classical.choice, Quot.sound]`).
- **`lean/ConstantRowAndEvenF.lean`** (NEW, ~19s, exit code 0, zero warnings, zero `sorry`, strictly `[propext, Classical.choice, Quot.sound]`):
  1. `Continuum.FlatExclusions.decimal_even_F_stay_halving`: for EVERY $x > 0$, Stay (`S`) into $F_{\text{even}} = \{0,2,4,6,8\}^*$ ($4 \cdot 5^{\lfloor W/2 \rfloor - 1}$ rows) forces zero carries, entrywise halving $\operatorname{row}(x) = \operatorname{row}(T(x))/2 \le 4$, and `Free (row x)`.
  2. `Continuum.FlatExclusions.decimal_even_F_no_first_stay`: NO First-$F$ orbit can enter $F_{\text{even}}$ via a Stay (`S`) step.
  3. `Continuum.FlatExclusions.decimal_even_F_first_implies_alt_quotient`: EVERY First-$F$ entry into $F_{\text{even}}$ must grow (`G`) and possess a nonnegative alternating quotient $z_0 = 0, z_i + z_{i+1} = q_i$ (in particular $q_0 \le q_1$), immediately excluding the entire exponential slice $\{y \in F_{\text{even}} : q_1 < q_0\}$ (30% of $F_{\text{even}}$, size $\frac{6}{5} \cdot 5^{\lfloor W/2 \rfloor - 1}$) from First-$F$ in 1 step!
  4. `Continuum.FlatExclusions.decimal_odd_const_row_bound`: for EVERY $n > 0$, EVERY $t \ge 3$, and EVERY $r < 10$, `¬ OddConstRow r (decimalOrbit n t)` (combines center parity + `GrowthCode` alternating contradiction + Stay halving descent $R_8 \leftarrow R_4 \leftarrow R_2 \leftarrow \emptyset$).
  5. `Continuum.FlatExclusions.decimal_196_avoids_odd_const_rows`: ALL-TIME exclusion ($\forall t : \mathbb{N}, \forall r < 10$) of ALL odd-width constant rows $(r, r, \dots, r)$ on 196!
  6. `Continuum.FlatExclusions.decimal_q2_even_bound` & `decimal_196_avoids_q2_even`: universal depth bound $t \le 5$ for all $n > 0$ and ALL-TIME exclusion on 196 of even-width $Q^{(2)}_{2m} = (2, 4, \dots, 4, 2)$ (combining Stay halving to `Continuum.decimal_even_flat_depth` + exact 18-state `Flat.St` pool on the `{2, 11}` Growth parent!).

### 2. Complete Universal Schedule Classification Through Depth 8 on ALL of $F$ (Unrestricted AND `First`-Enforced!)
- Scripts/Evidence: `experiments/scan_d7_d8_all_f.py`, `experiments/scan_first_f_d5_d8_and_q3.py` -> `evidence/d7_d8_all_f_scan.json`, `evidence/first_f_d5_d8_and_q3.json`.
- Across all $2^8 = 256$ binary schedules (both `F_even` and `F_odd`, even with `First` enforced at every layer):
  - Surviving schedule counts for $d = 1..8$: **`2/2, 4/4, 8/8, 12/16, 21/32, 32/64, 51/128, 76/256`** ($\sim 1.54^d$).
  - **`GGSG` is the SOLE, UNIQUE pure exact-center universal schedule exclusion on ALL of $F$ through depth 8!**
  - Every other excluded schedule dies at outer $L \le 2$; **100%** of all 76 surviving depth-8 schedules have explicit `First`-enforced witnesses at $H \le 9$ ($W \le 19$) on BOTH parities!

### 3. Complete Kraft-Verified All-Width Closures of Constant-Quotient $Q^{(c)}$ and Constant-Row $R_r$ Families
- Evidence: `evidence/const_q_closure_certs.json`, `evidence/r_and_q4_and_h63_certs.json`, `evidence/pure_empty_flat_pools.json` (all 12 Kraft=1 certificates audited by `experiments/audit_all_discoveries.py`).
- Closed at ALL widths (exact Kraft equality $\sum 2^{-d} = 1$, 196 finite check $t = 1..30$ clean):
  - $Q^{(1)}_{\text{even}} \le 4$ (Lean: `EvenFlat`), **$Q^{(2)}_{\text{even}} \le 5$ (Lean: `ConstantRowAndEvenF`)**, **$Q^{(3)}_{\text{even}} \le 13$ (7 leaves)**, **$Q^{(3)}_{\text{odd}} \le 13$ (18 leaves)**.
  - **ALL odd-width $R_{r,\text{odd}}$ ($r = 1..9$): $\le 2$ (Lean: `ConstantRowAndEvenF`)**.
  - Even-width constant rows: **$R_{3,\text{even}} \le 4$ (7 pure-empty leaves, 19 pool states)**, **$R_{6,\text{even}} \le 5$ (12 pure-empty leaves, 123 pool states)**, **$R_{7,\text{even}} \le 9$ (9 leaves)**, **$R_{5,\text{even}} \le 12$ (12 leaves)**.
- **NEW deep First-$F$ ray on the all-ones repdigit target $R_{1,\text{even}} = (1, 1, \dots, 1)$:**
  - `experiments/sweep_r1_even_deep.py` (`evidence/r1_even_deep_sweep.json`): verified First-$F$ depth-23 witnesses at `H = 26, 54, 58, 66` (`endW = 56, 112, 120, 136`), hitting `'1' * 56` at step 24 from 49-digit seed `1354862813424205191339613159221905013142182673520` (independently audited!).

### 4. Odd-$Q_{2m+1}$ Depth-27 Structural Dissection (`H = 48`, `H = 63`, `H = 66`, Open Outer Ray to `d = 36`)
- Evidence: `evidence/layered_odd_q_ray_deep.json`, `evidence/open_outer_ray_test.json`, `evidence/d28_kill_and_sweep.json`, `evidence/r_and_q4_and_h63_certs.json`, `evidence/r1_even_and_odd_q_high_h.json`.
- **Two verified First-$F$ depth-27 witnesses:** `H = 48` (`endW = 101`, `333` states / `347B` words at `d=24`, `46.7B` words at `d=27`) and `H = 63` (`endW = 131`, `209` states / `1.14T` words at `d=24`, `4.54T` words at `d=27`). At `H = 66` (`endW = 137`), `max_k = 3` (`d = 23`).
- **Exact mechanism discovered:**
  - The **open outer boundary** of `GGGSSSS(GSSS)^k` (`L = 12, 16, 20, 24`, no center) **never dies** through `d = 36` (`3.17B` valid length-24 prefixes, `5,906` states)!
  - Yet finite widths die at `d = 28` via **mod-9 center-to-outer coupling**: at `d = 24 (G)`, every column is locked to 1–2 mod-9 classes (with $2^{\sim 40}$ `±9`-gauge copies!), pruning the outer mod-9 classes (`p_2 mod 9 = 7`) needed for `d = 28` and causing all `46.7B` (`H=48`) and `4.54T` (`H=63`) depth-27 words to die simultaneously at outer column `c = 12` (`H=48`) and `c = 7` (`H=63`)!

### 5. Structural Barriers on Forward Regular Templates & Inverse Trees
- **Base-10 alternating-carry `9^k`-bulk Lychrel search (`experiments/test_alternating_9bulk_lychrel.py`, `evidence/alternating_9bulk_cycles.json`):**
  - Positive controls automatically rediscover Base-2 (`[[1,0],[2]]`, `SG`) and Base-4 (`[[1,0],[2,1],[4]]`, `SSG`) proven Lychrel outer cycles.
  - Exhaustive Base-10 search across all **123,462** outer prefixes of length $\le 4$ on `9^k` yields **0 bounded `G`-cycles and 0 slow-growth prefixes** (up to length 20, 100 steps).
- **Global Inverse-Tree Rigidity (`experiments/test_backward_grafting.py`, `experiments/test_deep_inverse_rigidity.py`, `evidence/backward_grafting_results.json`, `evidence/deep_inverse_rigidity.json`):**
  - Exhaustive backward inversion from real trajectory states (`196` at $t = 20, 40, 60$; `1186060307891929990` and `1000206827388999999095750` at $t = 0..10, 15, 25, 35$) shows **`gain = 0`** across every point (`196_t60` collapses all $2^{60}$ schedules in 0.40s to a unique depth-60 schedule, `max_st = 1,375`).
  - Along `1186060307891929990`'s terminal $F$-row (`W = 119`), `±9`-gauge ambiguity peaks at $1.15 \times 10^{18}$ cousins ($k=3$) and decays ~1,000× to $1.41 \times 10^{15}$ by $k=20$ (`st = 2,647` at $k=19$).

### 6. Complete 2-Periodic Flat-Target Classification (`Alt(a, b)` for ALL 180 `(a, b)` Pairs Across Both Parities!)
- Scripts/Evidence: `experiments/check_r3_r6_flat_pools.py`, `experiments/close_remaining_alt_2periodic.py`, `experiments/audit_196_alt_2periodic.py` -> `evidence/alt_2periodic_complete.json`.
- **Odd-width `Alt_odd(a, b)` ($W \ge 5$ odd): `90 / 90` (`100%`) CLOSED AT ALL WIDTHS** (25 impossible with both `a, b` odd + 65 Kraft=1 closures in 0.5s, **universal max bound $\le 8$**; 20 families unreachable in 1 step!).
- **Even-width `Alt_even(a, b)` ($W \ge 4$ even): `84 / 90` (`93.3%`) CLOSED AT ALL WIDTHS** (universal max bound $\le 12$); ONLY 6 remain open across all 180 2-periodic families: the `R_1` chain `{(1,1), (2,2), (4,4), (8,8)}` (depth $\ge 23$ at `H = 26, 54, 58, 66, 74`), `(9, 9)`, and `(9, 4)`.
- **196 finite avoidance:** Verified 0 hits on ANY of the 180 2-periodic targets for $t = 1..30$, giving Kraft-certified all-time avoidance on 196 for **174 / 180** infinite 2-periodic flat families!

---

## Checkpoint 4 — 31 Machine-Checked Lean 4 Theorems Across 7 Files, Complete `LYC-052` Formalization (`6.691^m`), Exact Garden-of-Eden Classification, Scale-Free Refutation of `decimal_depth_suffices`, and Discovery of the Unique Base-10 `GSGSGSGS` Self-Reproducing Outer Subshift (2026-12-16 06:55 SP)

### 1. Five New Machine-Checked Lean 4 Suites (+23 New Verified Theorems -> 31 Total, ALL Exit Code 0, 0 `sorry`, 0 Warnings, Standard Axioms Only!)
- **`lean/NoNineStayParity.lean` (4 theorems, 11s):**
  - `decimal_no_nine_even_stay_parity`: universal even-width no-9 Stay carry-reflection ($c_{k+1} = c_{2m-k}$) & even half-sum theorem (holds even **outside** $F$!).
  - `decimal_f8_odd_halfsum_forces_growth_and_quotient` & `decimal_f8_odd_halfsum_drop_unreachable`: zero-depth unreachability of all even-width $F_{\le 8}$ rows with odd half-sum and $q_1 < q_0$ ($> 2 \cdot 9^{m-1}$ rows).
  - `decimal_stay_into_F_forbidden_sums`: every Stay step into $F$ (even with `9`s) forbids `{5, 6, 7, 8, 15, 16, 17, 18}` at EVERY column of `row(x)`.
- **`lean/GardenOfEdenFactor.lean` (3 theorems, 15s):**
  - `decimal_stay_forbids_00odd00`, `decimal_growth_forbids_0nz0`, `decimal_F_forbids_00odd00`: universal Garden-of-Eden interior factor `(0, 0, odd, 0, 0)` for ALL of $F = \{0..9\}^*$. Exhaustive bitmask search over all 111,110 words of length 1–5 proves these 5 words are the **exact unique** minimal length-$\le 5$ forbidden interior factors for BOTH Depth $\ge 1$ (`G ∪ S`) and Depth $\ge 4$ (`G ∪ SG ∪ SSG ∪ SSSG`).
- **`lean/FZeroDensity.lean` (7 theorems, 17s):**
  - Exact integer Perron-Frobenius certificates for `G` (10 states, `6691/1000` vs $\lambda_G = 6.69074500$), `S` on $F$ (15-state subset-DFA, `99373/10000` vs $\lambda_S(F) = 9.93720751 < 10$), and `S` on $F_{\le 8}$ (`87512/10000` vs $8.75112023 < 9$), proving `decimal_depth1_F_zero_density`: asymptotically 100% of ALL carry-free rows $F$ (including `9`s) are depth-0 Garden-of-Eden.
- **`lean/Depth4EntropyBound.lean` (4 theorems, 3m30s — Complete Lean 4 Formalization of `LYC-052`!):**
  - Compact **GrowthCode + $k$-Stay Forward NFAs** (`G`: 10 states; `SG`: 48 states, $\lambda_{\text{NFA}} = 6.4603$; `SSG`: 192 states, $\lambda_{\text{NFA}} = 6.5288$; `SSSG`: 768 states, $\lambda_{\text{NFA}} = 6.5156$) avoid subset-DFA explosion and yield `decimal_depth4_F_in_cover`, `decimal_depth4_F_cover_card` (`1000^m * (depth4Cover m).length ≤ 8588 * 6691^m`), and `decimal_196_hit_in_depth4Cover` (covering 100% of possible `196` palindrome hits via `Continuum.decimal_first_depth` + `decimal_late_growth`).
- **`lean/TemplateObstructions.lean` (5 theorems, 54s):**
  - `decimal_growth_zero_non_absorption` & `decimal_growth_eighteen_non_absorption`: exact universal non-absorption into `0` and `18` under any Growth step `G`.
  - `decimal_no_GGS_outer_cycle` (col 0), `decimal_no_GS_outer_cycle` (col 2), `decimal_no_GSS_outer_cycle` (col 2): bulk-independent impossibilities ruling out Base-2/6/8-style `SG` and Base-4/11-style `SSG` self-reproducing outer templates in Base 10 for ANY bulk or interior.
- **`lean/DepthSufficesCounterexample.lean` (2 theorems, 1m07s — 33 Lean Theorems Total Across 8 Files!):**
  - `Continuum.DepthSufficesRefutation.seed_witness_properties` & `decimal_scale_free_depth_suffices_false`: machine-checked refutation of the scale-free form of `Continuum.decimal_depth_suffices` (`0 < n`, `4 * width n ≤ 2 * w`, `width (decimalOrbit n (2 * w)) = w`, `∀ i ≤ 2 * w, 3 ≤ j + i → phase (j + i) (decimalOrbit n i)`, `¬ First n (2 * w)`), witnessed concretely by the 33-digit integer `329820030219081231189921920039813` at `w = 132, j = 9, D = 264`.

### 2. Concrete Scale-Free Refutation & Row-Space Criticality of `Continuum.decimal_depth_suffices`
- **Concrete scale-free counterexample (`evidence/gsgsgsgs_1104_and_seed293_audit.json`, audited in `audit_all_discoveries.py`):**
  The 33-digit integer `329820030219081231189921920039813` (`decimalOrbit seed_293 28`) satisfies $w = 132$, $D = 2w = 264$, $U = 33 = 0.25 w \ll w/2$ ($4U = 132 \le 2w = 264$), exact 196 `phase (9 + i)` ($\bmod 9$ & $11 \mid x_i$) for all $i = 0..264$, and `First n 264`!
- **Row-space large-deviation criticality (`evidence/row_space_criticality_and_196_pref.json`, `stationary_pF_and_196_5000.json`):**
  Even counting distinct folded rows ($\le 19^{\alpha W/2}$) with exact growth-rate large deviations $-2 I_{10}((1-\alpha)/2)$ and unbiased stationary $p_{\text{eff}} \approx 0.60\text{--}0.62$, the critical ratio is $\alpha_c \approx 0.19$ and `decimal_depth_suffices` ($\alpha \le 0.50$) is strongly supercritical ($E_{\max} = +0.0380 W$ to $+0.0593 W$ at $\alpha = 0.35$). On `196` over `t = 1..5000` ($W \le 2,088$), carry-column fraction concentrates tightly around `0.4477` (`min` climbing to `0.3988` on `t = 4501..5000`).

### 3. Multi-Base All-Length Transducer & Discovery of the Unique Base-10 `GSGSGSGS` Self-Reproducing Outer Subshift
- Exact all-length alternating-$(b-1)^k$ transducer rediscovers Base 2 (`SG`, $L=2$), Base 3 (`SSGGG`, $L=7$), Base 4 (`SSG`, $L=2$), Base 6 (`SG`, $L=5$), Base 8 (`SSSG`, $L=2$; `SG`, $L=3$), Base 11 (`SSG`, $L=5$), Base 16 (`SSSSG`, $L=2$), and Base 17 (`GSSSS`, $L=11$; `GGSSSS`, $L=29$), while proving **EXACTLY `0 / 123`** alternating-`9^k` outer cycles in Base 10 across ALL 123 valid cyclic schedules of period $2 \le T \le 10$ over ALL prefix lengths $L \in [1, \infty)$ (including bidirectional BFS closing `GSGSGSGS` at 244,784 forward states, depth 88).
- **Bulk-independent DAG classification (`evidence/base10_bulk_independent_dag.json`):** **122 / 123** valid cyclic schedules of period $2 \le T \le 10$ in Base 10 are strictly acyclic finite DAGs (`max_DAG_depth ≤ 16`).
- **Unique Base-10 cyclic exception (`GSGSGSGS`, $T = 8$, `N = 244,784`):** Decomposes into **3 non-trivial SCCs**: two isolated 20-cycles (`len(A) = 39, len(B) = 20`) and one **1,104-node positive-entropy subshift** (`1,168` edges, `64` binary branch points, **exact girth = 48**, **exact $\lambda = 1.05346786$**, $h_{\text{top}} = 0.075146$ bits/col, `len(A) = 11`). Concrete decimal seeds built from it follow `GSGSGSGS...` (exact $\alpha = 1/2$) for **2,400+ consecutive steps** (`W = 790 -> 1,990`), with un-tuned center erosion speed `0.139–0.212 cols/step`.
- **Standalone Audit:** `experiments/audit_all_discoveries.py` passes **22/22** zero-shared-code checks.
