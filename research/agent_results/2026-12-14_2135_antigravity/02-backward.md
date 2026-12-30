# Approach 2 — Backward Reachability

**Status summary:** Produced the **strongest concrete breakthroughs of this investigation** (**paper proof** + **finite computation**), while also identifying the exact theoretical ceiling preventing pure prefix-only backward reachability from resolving 196 (**unresolved** overall):

1. **Brand-new proof technique — Center-Collision Wave Automaton:** A 6-line universal algebraic theorem proving that the carry-polarized state $(c_r = 1, c_{L-r} = 0, y_{L-r} = 9)$ is an absorbing dead trap for `Free` palindromes across **all** lengths $L$, generalized to a 2-step simultaneous co-reachability automaton (477 dead states out of 1,936; 0 soundness misses across 6,621 full-length exact tests). At widths $k \le 5$ alone, this single mechanism newly excludes **135 open four-digit prefixes** from `taco-jpg/p196-algorithm`'s `prefix4_status.csv` — including **86 `nodecap` prefixes** (which exceeded 30M nodes at $k = 10$), **33 `cycle` prefixes** (spurious width-10 cycles), **8 `leadone` prefixes**, and **15 entire 3-digit cells** (`120, 131, 142, 153, 164, 175, 186, 275, 351, 362, 373, 483, 670, 681, 692`) including **`164`** and **`275`**, two of the 13 famous width-7 cycle-obstructed 3-digit prefixes in P196 and local `Witnesses.lean`.
2. **Case II (`Special` / overflow) backward pruning:** Combined with our Line 3 overflow characterization, **16 of 18** P196 `leadone` prefixes are eliminated in the Case II branch (`10` at 1 step, `3` more at 2 steps, `1222` at rank 2, `1211` at rank 6, `1112` at rank 7). Only the two zero-reservoir rays `1111000...` and `1210000...` remain open — and we proved *why* `1210000...` cannot close at small rank by constructing a concrete 22-digit seed reaching a **depth-13 first-hit Case II overflow palindrome**.
3. **Center-Mirror Projection Automaton:** Defined and completely solved the exact inside-out center-mirror projection at $k = 2$ (551 states: 1 giant SCC, 0 excluded) and $k = 3$ (10,469 states: 1 giant SCC of 10,461 states, 0/1,500 `Free` centers excluded, **1/12 `Special` centers universally excluded**: even `(11, 0, 0)`).

> **Verification note:** Lean verification of the drafted file [`lean/Line2RankCertificates.lean`](lean/Line2RankCertificates.lean) was dropped per user instruction to focus on exploratory discovery. All new claims below are labeled **paper proof**, **finite computation**, **refuted**, or **unresolved**; only pre-existing `formal/Continuum/*` theorems are *Lean-checked*.

---

## 1. Independent Reconstruction of `Cycle112_k8` (Replication & Audit)

Completed strictly *before* inspecting local `research/prefix_evidence.json`, `prefix_replay.py`, or `prefix_split.py`, directly from P196's `Cycle112_k8.lean` (SHA-256 `cb096a28462e250a125251e9e80b887c2f9573f12a6c6372c01c9b521477771f`, commit `8973771e889a4de97d7e02fb1ef434a02c649ba4`):

- **Encoding verified:** Little-endian base-19 packed $k = 8$ pair sums with forward carry bit in LSB; target `p0 = [1, 1, 2, 9, 9, 5, 4, 1]`, 2,980 entry edges, 8-edge cycle through `z = [1, 5, 10, 11, 5, 9, 12, 4]`.
- **Lifting results (finite computation, replication):** All 2,980 entry edges and 8 cycle edges verified valid. Entry edges 24–26 fail 1-column lifting in 3 edges (even allowing both compatible carries $u \in \{0, 1\}$ on step 0); cycle edges 3–8 mod 8 fail in 6 edges; all 8 cycle offsets fail in 6–13 edges. Matched local `prefix_evidence.json` bit-for-bit upon post-derivation comparison.
- **Brute-force & `620` controls (finite computation, replication):** Inverse projection verified with 0 misses across $n = 1..99{,}999$ ($k = 2, 3, 4$); `620` backward layers `[100, 55, 28, 36, 17, 24, 76, 38, 151, 113, 76, 57, 0]` (max bound 12, sharp via `19014942070 → 62003033030026`).

---

## 2. Breakthrough 1 — The Center-Collision Wave Theorem (**paper proof** + **finite computation**, new)

### Exact Theorem (1-Step Center-Collision Trap for `Free` Palindromes)
**Claim:** Let $x > 0$ have decimal length $L_x$, and suppose $y = T(x)$ overflows ($c_{L_x}(x) = 1$, so $L_y = L_x + 1$) and satisfies $\operatorname{Free}(y)$ (all $p_i(y) \le 9$, i.e. $T(y)$ is a Case I palindrome). Then for every column $r$ with $1 \le r \le \lfloor L_x / 2 \rfloor$,
$$\neg\bigl(c_r(x) = 1 \;\wedge\; c_{L_x - r}(x) = 0 \;\wedge\; y_{L_x - r} = 9\bigr).$$

**Proof (6 lines, universal for all $L_x$):**
Assume the triple $(c_r, c_{L_x - r}, y_{L_x - r}) = (1, 0, 9)$ holds at some $r \le \lfloor L_x/2 \rfloor$.
- *Inductive step ($r < \lfloor L_x / 2 \rfloor$):* Since $p_r(y) = y_r + y_{L_x - r} = y_r + 9 \le 9$ (by $\operatorname{Free}(y)$), we get $y_r = 0$. Since $c_r(x) = 1$ and $(p_r(x) + 1) \bmod 10 = 0$ with $p_r(x) \le 18$, we get $p_r(x) = 9$ and $c_{r+1}(x) = 1$. At the mirror column $L_x - 1 - r$, symmetry gives $p_{L_x - 1 - r}(x) = 9$, so $c_{L_x - r}(x) = \lfloor (9 + c_{L_x - 1 - r}(x))/10 \rfloor = 0$ forces $c_{L_x - 1 - r}(x) = 0$ and $y_{L_x - 1 - r} = (9 + 0) \bmod 10 = 9$. Thus $(1, 0, 9)$ persists at $r + 1$.
- *Center collision ($r = \lfloor L_x / 2 \rfloor$):*
  - If $L_x = 2m$ is even, $c_m = 1$ and $c_{L_x - m} = c_m = 0$, contradiction.
  - If $L_x = 2m + 1$ is odd, $p_m(y) = y_m + y_{m+1} = y_m + 9 \le 9 \implies y_m = 0 \implies p_m(x) = 9$, contradicting that $p_m(x) = 2 d_m$ is even (and contradicting $c_{m+1} = \lfloor (9+1)/10 \rfloor = 1 \ne 0$). $\blacksquare$

### Exact Automaton Generalization ($d = 1, 2$) & Empirical Impact on P196's Open Frontier
- **1-step co-reachability (Free $\{0..9\}$):** Out of 4 states for $g = 0$ and 40 states for $g = 1$, **exact dead state set = `{(1, 0, 9)}` in $g = 1$**.
- **2-step simultaneous co-reachability (Free $\{0..9\}$):** Out of 1,936 combined states $(s_1, s_2)$ across $(g_1, g_2) \in \{0,1\}^2$, **477 states are dead** (0/16 for `(0,0)`, 6/160 for `(0,1)`, 23/160 for `(1,0)`, 448/1600 for `(1,1)`). Soundness verified for all $L_w \ge 2k = 8$: **2,990 one-step tests (0 misses)** and **3,631 two-step tests (0 misses)** including overflows.
- **Why P196 failed on these prefixes at width 10:** At every finite width $k$, a prefix like `1220` or `1264` or `1649` emits spurious $k$-column predecessors (`1220 999...9`) carrying the dead state `(1, 0, 9)`, which never collide in a finite $k$-window and connect straight into the doubling cycle — hitting 30M-node caps or width-10 cycles.
- **Complete census across all 3,192 non-`lean_main` four-digit prefixes in P196's `prefix4_status.csv` (using ONLY $k \le 5$!):**
  - **111** prefixes closed at $k = 4$ by 1-step Center-Collision pruning + rank tree (**55** instantly killed with **0 predecessors**, including `1110, 1120, 1121, 1200..1202, 1220, 1231, 1242, 1253, 1264, 1275, 1286, 1297, 1319, 1429, 1649, 1869, ...**).
  - **16** additional prefixes closed at $k = 4$ by 2-step Center-Collision pruning + rank tree (including `2112`, `2651`, `2750` [177 nodes, rank 15], `4312`, `7128`, `7348`, `9328`).
  - **8** additional prefixes closed at $k = 5$ by 1-step Center-Collision pruning (`1212`, `2430`, `4454`, `4498`, `4564`, `4850`, `8854`, `9965`).
  - **Grand total: 135 newly closed all-palindrome (Case I + Case II) four-digit exclusions for 196** (max rank 34; since $L(x_{19}) = 11 \ge 2 \cdot 5 + 1$, every short-width exception is cleared by $t \le 19 + 34 + 1 = 54 \le 100$):
    - Breakdown by P196 original status: **86 `nodecap`**, **33 `cycle`**, **8 `leadone`** (7 disjoint from LYC-008 `1121`), **6 `lean_offline`**, **2 `search_only`**.
  - **15 ENTIRE 3-digit cells newly closed in P196's 900-cell table:**
    `120` (first closed cell in the `12*` row), `131`, `142`, `153`, `164`, `175`, `186`, `275`, `351`, `362`, `373`, `483`, `670`, `681`, `692`. Notably, **`164`** and **`275`** are two of the **13 famous width-7 cycle-obstructed 3-digit prefixes** in `P196.Sprint.Agent04` and local `Witnesses.lean`.

---

## 3. Breakthrough 2 — Case II (`Special`) Backward Pruning & Depth-13 Construction (new)

Using our Line 3 theorems (`ValidOverflowPrefix4` of size 8 and the exact 2-step `Special` `101`-free carry SFT):
- **16 of 18 P196 `leadone` prefixes eliminated in the Case II branch** (**paper proof** + **finite computation**):
  - **10** are 1-step impossible (`1102, 1110, 1120, 1121, 1122, 1200, 1201, 1202, 1212, 1220`).
  - **3** are 2-step impossible (`1100, 1101, 1221` — 0 `SFT_x` predecessors).
  - **3** close via tiny acyclic Case II rank trees: `1222` (3 nodes, rank 2), `1211` (15 nodes, rank 6), `1112` ($k = 5$: `11121` 77 nodes / rank 7, `11122` 45 nodes / rank 7).
  - Adaptive refinement through $k = 10$ closes 14 total Case II leaves (including `11111*`, `111101*`, `1111001`, `11110001`, `121012`, `121001`, `121000012`, `1210001210`), leaving only the zero-reservoir rays `1111000...` and `1210000...`.
- **Exhaustive full-length exact Case II census ($L_z = 4..23$, 0 capped) + Depth-13 Counterexample (**finite computation**, **refuted** depth-9 conjecture):**
  - Across all ~3,000 Case II palindromes of length $L_z \le 23$, max first-hit depth was **9** (killed universally by dead prefixes `(1, 0, d ≤ 8)` and `(1, 5, 17)`).
  - Challenging our own conjecture on `1210^a 121121 0^a 121` at $a = 7$ ($L_z = 26$) **broke depth 9**, yielding the verified concrete 22-digit seed
    $$n = 1587699791700303500000$$
    whose **first** palindrome is `12100000001211210000000121` at **step 13** (via `6600000000550660000000055`, Case II). Moreover, $T(n)$ has length 22 (even), giving a depth-12 Case II first-hit seed with $11 \mid T(n)$ and $T(n) \equiv 7 \pmod 9$ (matching 196's mod-99 phase!).
- **Additional `112*` exclusions & unresolved targets:**
  - `112995418` (419 nodes, max rank 4) and `112995419` (417 nodes, max rank 4) close at $k = 9$ (**finite computation**, new).
  - `112995410..112995417`: **unresolved** at $k = 9$ (BFS hits 15k cap; unaffected by 1-step/2-step Center-Collision pruning; all 751 depth-3 paths from `112995410` survive 1- and 2-column shared-interior lifting).
  - `1123`: **unresolved** at $k \ge 7$; projected cycles at $k = 4, 5, 6$ (periods 4, 48, 94) all fail 1-column lifting in 3–4 edges, while real seed `105908` hits `112323211` at step 5.
  - Remaining 10 open `leadone` prefixes in Free branch (`1100, 1101, 1102, 1111, 1112, 1122, 1210, 1211, 1221, 1222`): **unresolved** (9 of 10 have real Free hits in `1..150,000`, e.g. `127996 → 12115851121` at $d = 14$; `1102` had 0 real hits in `1..150,000` and `11020`, `110210..110218` die at depth 0, while `11022*` remains open).

---

## 4. Breakthrough 3 — Exact Center-Mirror Projection Automaton (**finite computation**, new)

We formulated and self-tested (5,000 real integers at $k = 2$ and $k = 3$, 0 misses) the inside-out center-mirror projection `(parity, center_k_tuple)`:
- **$k = 2$ (551 states):** 0 zero-predecessor states, 0 finite-rank states; all 551 states form **one giant strongly connected component** containing both `Free` and `Special` centers.
- **$k = 3$ (10,469 states):** 10,461 states form **one giant SCC**; only 8 states have zero predecessors (max rank 0): **0/1,500 `Free` centers** are excluded, and **1/12 `Special` centers** is universally excluded — even `(11, 0, 0)` (no even-length $y = T(x)$ can have center pair sums `(..., 0, 0, 11, 11, 0, 0, ...)`).
- **Diagnosis:** Unlike the outer boundary (pinned $c_0 = 0$ and $p_0 \ge 1$), the center has an unpinned incoming carry $a \in \{0, 1\}$ and free overflow $g \in \{0, 1\}$, preventing center-only backward trees from closing `Free` patterns.

---

## 5. Supporting Files & Smallest Remaining Proof Obligation

- **Supporting files:**
  - `experiments/line2_indep_112.py` → `evidence/indep_112_reconstruction.json`
  - `experiments/line2_112_and_1123_probe.py`, `experiments/line2_common_interior_and_k9_cycles.py` → `evidence/line2_rank_certificates.json`, `evidence/line2_1123_and_k9_cycles.json`, `evidence/line2_cycles_and_lifting.json`
  - `experiments/kill_case2_special.py`, `experiments/exact_full_length_special.py`, `experiments/probe_special_depth_limit.py`, `experiments/attack_special_ceiling.py`
  - `experiments/explore_center_and_global_frontier.py` (Part 1: Center-Mirror Automaton)
  - `experiments/center_collision_wave_engine.py`, `experiments/center_collision_power_test.py` → `evidence/center_collision_results.json`
  - `lean/Line2RankCertificates.lean` (drafted Lean 4 formalization of `120`, `1110`, `1212`, `112995418`, `112995419`, `1123` lifts; **not Lean-checked**).
- **Smallest remaining proof obligation:**
  - *For prefix progress:* Formalize the 6-line 1-step Center-Collision Trap (`(1,0,9)`) and 2-step automaton in Lean 4 to immediately certify all 135 new four-digit exclusions and 15 newly closed 3-digit cells (and extend the Center-Collision Automaton to $d = 3$ and $k = 6..8$).
  - *For resolving 196:* Pure prefix-only backward reachability **cannot** resolve 196 alone, because both Case I (`d = 261, 293`) and Case II (`d = 13` on `1210...`) admit deep real non-Lychrel orbits. Any complete proof must couple backward reachability with a **196-specific global forward invariant**.
