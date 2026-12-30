# Universal Even-$F$ Stay-Halving, Constant-Row Exclusions, and Structural Barriers

**Run:** `2026-12-15_2207_settle-196`\
**Status of decimal 196:** **OPEN** (no all-time avoidance proof for all of $F$; no palindrome hit).

This note records four rigorously separated families of new results established during the autonomous settlement investigation:

1. **Machine-checked Lean 4 theorems (`lean/ConstantRowAndEvenF.lean`):**
   - Universal Even-$F$ Stay-Halving and First-$F$ Stay-Exclusion for the entire exponential slice $F_{\text{even}} = \{0, 2, 4, 6, 8\}^* \cap F$ ($4 \cdot 5^{\lfloor W/2 \rfloor - 1}$ rows).
   - Universal Odd-Width Constant-Row Exclusion for ALL $r \in \{1..9\}$ ($t \le 2$ for every positive integer $n > 0$; all-time exclusion $\forall t \ge 0$ on 196).
   - Exact Stay-reduction of even-width $Q^{(2)}_{2m} = (2, 4, \dots, 4, 2)$ directly to `Continuum.decimal_even_flat_depth` ($Q^{(1)}_{2m}$).
2. **Complete Kraft-verified all-width schedule-tree closures (Python exact-center + sound `SharedHistory.pull` certificates):**
   - Constant-quotient targets $Q^{(c)}_W = (c, 2c, \dots, 2c, c)$: $Q^{(1)}_{2m}$ ($\le 4$), $Q^{(2)}_{2m}$ ($\le 5$, 11 pure-empty leaves), $Q^{(3)}_{2m}$ ($\le 13$, 7 leaves), $Q^{(3)}_{2m+1}$ ($\le 13$, 18 leaves).
   - Even-width constant rows $R_{r, 2m} = (r, r, \dots, r)$: $R_{3, 2m}$ ($\le 4$, 7 pure-empty leaves, 19 total pool states), $R_{6, 2m}$ ($\le 5$, 12 pure-empty leaves, 123 total pool states), $R_{7, 2m}$ ($\le 9$, 9 leaves), $R_{5, 2m}$ ($\le 12$, 12 leaves).
3. **New deep First-$F$ ray on the all-ones repdigit target $R_{1, 2m} = (1, 1, \dots, 1)$:**
   - Verified depth-23 First-$F$ witness at `startW = 49 -> endW = 56` (`GGGSSSS(GSSS)^3 SSS`), hitting the 56-digit repdigit palindrome `111...1` at step 24 (27 digits shorter than odd-$Q_{83}$'s depth-23 witness).
4. **Structural obstructions & dynamical diagnostics:**
   - Exhaustive non-existence of alternating-carry `9^k`-bulk self-reproducing Lychrel outer cycles of initial length $\le 4$ in base 10 (123,462 prefixes, 0 cycles), contrasted against automatic rediscovery of the exact base-2 (`[[1,0],[2]]`, `SG`) and base-4 (`[[1,0],[2,1],[4]]`, `SSG`) proven Lychrel invariants.
   - Strong global inverse-tree rigidity of real $T$-orbits (`196` at $t = 20, 40, 60$; 261-step and 293-step world-record delayed palindromes), showing zero off-trunk depth gain and exponential decay of `±9`-gauge ambiguity along the backward trunk.

---

## 1. Universal Even-$F$ Stay-Halving & First-$F$ Stay-Exclusion (Lean 4)

Define the exponential even-entry slice of carry-free rows:
$$F_{\text{even}} := \bigl\{ r \in F : \forall i,\ r_i \in \{0, 2, 4, 6, 8\} \bigr\}, \qquad |F_{\text{even}} \cap \Sigma^W| = 4 \cdot 5^{\lfloor W/2 \rfloor - 1}.$$

**Theorem 1 (`Continuum.FlatExclusions.decimal_even_F_stay_halving`).**\
Let $x > 0$ be any positive integer of width $L$, and let $y = T(x) = x + \operatorname{rev}_{10}(x)$. If $y$ stays at width $L$ (`width y = width x`) and $\operatorname{row}(y) \in F_{\text{even}}$, then:
1. Every carry in the addition $x + \operatorname{rev}_{10}(x)$ vanishes ($c_k = 0$ for all $0 \le k \le L$).
2. $\operatorname{row}(x)_i = \operatorname{row}(y)_i / 2 \le 4$ for every $0 \le i < L$.
3. In particular, $\operatorname{Free}(\operatorname{row}(x))$ already holds.

*Proof.* By outer-to-inner induction on $k \le \lfloor L/2 \rfloor$, assume $c_k = 0$ and $c_{L-k} = 0$ (base case $k = 0$: $c_0 = 0$ and Stay gives $c_L = 0$). From column $L - 1 - k$ (using row symmetry $p_{L-1-k} = p_k$):
$$p_k + c_{L-1-k} = y_{L-1-k} + 10 c_{L-k} = y_{L-1-k} < 10.$$
Hence $p_k < 10$, so at column $k$ we get $p_k + c_k = p_k < 10$, giving $c_{k+1} = 0$ and $y_k = p_k$. Summing the mirror pair gives
$$q_k = y_k + y_{L-1-k} = 2 p_k + c_{L-1-k}.$$
Since $q_k$ is even and $c_{L-1-k} \in \{0, 1\}$, we must have $c_{L-1-k} = 0$, closing the induction and yielding $p_k = q_k / 2 \le 4$. $\square$

**Corollary (`Continuum.FlatExclusions.decimal_even_F_no_first_stay`).**\
No First-$F$ trajectory can ever enter the $4 \cdot 5^{\lfloor W/2 \rfloor - 1}$-sized slice $F_{\text{even}}$ via a Stay (`S`) step; every First-$F$ entry into $F_{\text{even}}$ must be a Growth (`G`) step.

---

## 2. Universal Odd-Width Constant-Row Exclusion (Lean 4)

Define $\operatorname{OddConstRow}(r, x)$ to mean `width x % 2 = 1`, `width x >= 3`, and $\operatorname{row}(x)_i = r$ for all $i$.

**Theorem 2 (`Continuum.FlatExclusions.decimal_odd_const_row_bound` & `decimal_196_avoids_odd_const_rows`).**\
For every positive integer $n > 0$, every $t \ge 3$, and every $r \in \{0, \dots, 9\}$,
$$\neg \operatorname{OddConstRow}(r, \operatorname{decimalOrbit}\ n\ t).$$
For $n = 196$, finite verification of $t \in \{0, 1, 2\}$ (`row(196)=(7,18,7)`, `row(887)=(15,16,15)`, `width(1675)=4`) upgrades this to **all-time exclusion**:
$$\forall t : \mathbb{N},\ \forall r < 10,\quad \neg \operatorname{OddConstRow}(r, \operatorname{decimalOrbit}\ 196\ t).$$

*Proof.*
1. **Center parity:** At $m = \lfloor W/2 \rfloor$, $r = \operatorname{row}(x)_m = 2 d_m$, so $r$ must be even ($r \in \{2, 4, 6, 8\}$; $r \ge 1$ by leading-digit positivity).
2. **No Growth (`G`) predecessor:** Suppose $x \xrightarrow{G} y$ with $\operatorname{OddConstRow}(r, y)$ ($W(x) = 2m$, $W(y) = 2m+1$). By `Continuum.GrowthCode.regular`, the shifted code satisfies $1 \le \operatorname{code}(i) \le 10$ for all $i \le 2m$, so $\operatorname{swapEdge}(\operatorname{code}(i)) = \operatorname{code}(i)$. Then `GrowthCode.read` yields $\operatorname{code}(i) + \operatorname{code}(i+1) = r + 2$, forcing $\operatorname{code}(2k) = 1$ and $\operatorname{code}(2k+1) = r + 1$. Yet `GrowthCode.cell` at $i = m - 1$ gives $\operatorname{code}(m+1) = \operatorname{code}(m)$, forcing $r + 1 = 1 \implies r = 0$, contradicting $r \ge 1$.
3. **Forced Stay halving descent:** Every single predecessor of $\operatorname{OddConstRow}(r)$ must therefore be a Stay step; by Theorem 1 it halves to $\operatorname{OddConstRow}(r / 2)$. Thus $r \in \{2, 6\}$ have zero predecessors (since $r/2 \in \{1, 3\}$ is odd), $r = 4$ has depth $\le 1$ ($R_4 \leftarrow R_2$), and $r = 8$ has depth $\le 2$ ($R_8 \leftarrow R_4 \leftarrow R_2$). $\square$

---

## 3. Complete All-Width Classification of Constant-Quotient $Q^{(c)}$ and Constant-Row $R_r$ Targets

Evidence files: `evidence/const_q_closure_certs.json`, `evidence/r_and_q4_and_h63_certs.json`, `evidence/pure_empty_flat_pools.json`.

| Target Family | Pattern | Parity | All-Width Status | Universal Bound | Leaves (Empty / Prefix) | 196 $t=1..30$ |
| :--- | :--- | :--- | :--- | :---: | :---: | :---: |
| $Q^{(1)}_{\text{even}}$ | $(1,2,\dots,2,1)$ | Even | **CLOSED (Lean: `EvenFlat`)** | $\le 4$ | 6 (6 / 0) | Avoided |
| $Q^{(2)}_{\text{even}}$ | $(2,4,\dots,4,2)$ | Even | **CLOSED (Kraft=1; Stay in Lean)** | $\le 5$ | 11 (11 / 0) | Avoided |
| $Q^{(3)}_{\text{even}}$ | $(3,6,\dots,6,3)$ | Even | **CLOSED (Kraft=1)** | $\le 13$ | 7 (6 / 1) | Avoided |
| $Q^{(3)}_{\text{odd}}$ | $(3,6,\dots,6,3)$ | Odd | **CLOSED (Kraft=1)** | $\le 13$ | 18 (14 / 4) | Avoided |
| $R_{r,\text{odd}}$ ($r \in \{1,3,5,7,9\}$) | $(r,r,\dots,r)$ | Odd | **CLOSED (Lean: center parity)** | Impossible | — | Avoided |
| $R_{2,\text{odd}}, R_{6,\text{odd}}$ | $(2,\dots,2), (6,\dots,6)$ | Odd | **CLOSED (Lean)** | $\le 0$ | 2 (2 / 0) | Avoided |
| $R_{4,\text{odd}}$ | $(4,4,\dots,4)$ | Odd | **CLOSED (Lean)** | $\le 1$ | 3 (3 / 0) | Avoided |
| $R_{8,\text{odd}}$ | $(8,8,\dots,8)$ | Odd | **CLOSED (Lean)** | $\le 2$ | 4 (4 / 0) | Avoided |
| $R_{3,\text{even}}$ | $(3,3,\dots,3)$ | Even | **CLOSED (Kraft=1, 19 pool st)** | $\le 4$ | 7 (7 / 0) | Avoided |
| $R_{6,\text{even}}$ | $(6,6,\dots,6)$ | Even | **CLOSED (Kraft=1, 123 pool st)** | $\le 5$ | 12 (12 / 0) | Avoided |
| $R_{7,\text{even}}$ | $(7,7,\dots,7)$ | Even | **CLOSED (Kraft=1)** | $\le 9$ | 9 (pure+prefix) | Avoided |
| $R_{5,\text{even}}$ | $(5,5,\dots,5)$ | Even | **CLOSED (Kraft=1)** | $\le 12$ | 12 (pure+prefix) | Avoided |
| $Q^{(1)}_{\text{odd}}$ | $(1,2,\dots,2,1)$ | Odd | Open on `GGGSSSS(GSSS)^k` | $\ge 27$ (witnesses $W=101, 131$) | All non-ray closed $\le 17$ | Avoided |
| $R_{1,\text{even}}$ | $(1,1,\dots,1)$ | Even | Open on `GGGSSSS(GSSS)^k` | $\ge 23$ (witness $W=56$) | 19 closed / 7 open | Avoided |

---

## 4. Structural Obstructions on Forward Templates & Inverse Trees

1. **Alternating-Carry $(b-1)^k$-Bulk Lychrel Template Test (`evidence/alternating_9bulk_cycles.json`):**
   Every proven base-$2^k$ Lychrel invariant works on a folded bulk $(b-1)^k$ with bulk-preserving alternating carries $a_{\text{out}} + e_{\text{in}} = 1$. Our exact deterministic outer-cycle search immediately rediscovers:
   - Base 2 (`bulk = 1`): unique `G`-cycle `[[1, 0], [2]]`, period 2 (`SG`), `a_out = 01` (exact `10110` template).
   - Base 4 (`bulk = 3`): unique `G`-cycle `[[1, 0], [2, 1], [4]]`, period 3 (`SSG`), `a_out = 001`.
   - **Base 10 (`bulk = 9`):** across **all 123,462 outer prefixes of length $\le 4$** (up to length 20, 100 steps), **0 bounded `G`-cycles and 0 slow-growth prefixes** exist. Base 10 lacks a pure power-of-2 doubling wraparound ($1 \to 2 \to 4 \to 8 \to 16 \not\equiv 0 \pmod{10}$).
2. **Global Inverse-Tree Rigidity (`evidence/backward_grafting_results.json`, `evidence/deep_inverse_rigidity.json`):**
   Exhaustive layered-DAG backward inversion from single real $T$-orbit folded rows reveals strong rigidity:
   - `196` at $t = 20, 40, 60$ ($W = 11, 20, 29$): `max_d = t` (`gain = 0`), collapsing all $2^{60}$ schedules in 0.40s to a **unique** depth-60 schedule (`max_st = 1,375`, 204 total reachable schedule nodes).
   - `1186060307891929990` ($D = 260, W = 119$) and `1000206827388999999095750` ($D = 292, W = 132$) at $t = 0..10, 15, 25, 35$: `gain = 0` exhaustively (`rem_q = 0`, 0.03–0.24s).
   - Starting from the 119-digit terminal $F$-row of `1186060307891929990`, `±9`-gauge ambiguity initially peaks at $1.15 \times 10^{18}$ cousins ($k = 3$), then decays ~1,000× to $1.41 \times 10^{15}$ by $k = 20$ (`st = 2,647` at $k = 19$), while alternate schedule branches die almost immediately.
