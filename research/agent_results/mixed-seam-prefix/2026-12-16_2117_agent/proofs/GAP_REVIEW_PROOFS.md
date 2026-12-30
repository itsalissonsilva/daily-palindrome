# Short Proofs and Certified Reductions (`2026-12-16_2117_agent`)

All claims below carry their exact wave, period, and boundary quantifiers and link directly to their standalone reproducers, JSON evidence, and SMT-LIB2 solver certificates in this run folder.

---

## Theorem 1 (Completed 4-Phase Audit of the Width-1 Descent for `w1_C0 = [9, 0, 9, 18]`)

**Claim.** No finite decimal mirror-sum prefix starting at physical outer sum $p_0 = 17$ (any width $n \ge 1$, any starting phase $t \in \{0, 1, 2, 3\}$, periodic or aperiodic) can sustain the width-1 mixed-seam wave $I_0 = [9, 0, 9, 18]$ forever.

**Proof (auditing all four phases explicitly).**
Let $V[t]$ be the set of length-8 right-admissible suffixes surviving one frame from phase $t$ (with arbitrary incoming carry bits from the left). Direct exact enumeration (`experiments/audit_gaps_and_pin0_4bit.py`, `evidence/gap_audits_and_pin0_4bit.json`) establishes:

1. **Even phases ($t \in \{0, 2\}$) collapse unconditionally.** $|V[0]| = |V[2]| = 5$, and all 5 surviving suffixes end strictly in $I_t$ (4 positions). All 3 valid carry transitions into $V[(t+1)\bmod 4]$ decouple strictly (`strict_ok = 3, strict_fail = 0`): the closing seam transmits with the required terminal polarity and closing mixed-stay bit, and the updated suffix satisfies $A_{t+1} = B_{t+1} + I_{t+1}$ with $|B_{t+1}| = |A_t| - 2$.
2. **Odd phases ($t \in \{1, 3\}$) decouple strictly on the invariant subspace.** Unconditionally, $|V[1]| = |V[3]| = 752$ (non-wave suffixes exist that collapse into $I_{t+1}$ in one frame). However, any orbit that has passed an even phase $t-1$ enters odd phase $t$ with a suffix ending in $I_t$. Restricting $V[t]$ to the $82$ length-8 suffixes ending in $I_t$:
   - Every single one of the $82$ suffixes decouples cleanly (`good_decouple = 82, bad_decouple = 0`), and
   - Every single one of the $48$ valid carry transitions into $V[(t+1)\bmod 4]$ satisfies the strict converse check (`strict_ok = 48, strict_fail = 0`): verified terminal polarity, central sum, closing mixed-stay bit, and exact suffix identity $\mathrm{nxt} = \mathrm{cap}(b_{\mathrm{tail}}, t) + I_{(t+1)\bmod 4}$.
3. **Well-founded width descent.** Every surviving prefix of width $n \ge 8$ entering an even phase drops to width $n - 2$ in one frame while preserving the exact terminal wave suffix through the odd phase and back into the next even phase. By finite descent, any perpetual survivor of any width $n \ge 1$ must hit a survivor of width $n \in \{1, \dots, 7\}$ at some phase $t \in \{0, 1, 2, 3\}$.
4. **Base cases ($n = 1, \dots, 7$, all 4 phases).** Exhaustive check of all prefixes starting at $p_0 = 17$ in $V_n[t]$ for $n \in \{1..7\}$ and $t \in \{0..3\}$ yields **0** survivors past 10 frames (`surv10 = 0` across all 28 `(n, t)` pairs). $\square$

---

## Theorem 2 (Exact 4-Bit Pinned Interface Classification on Primary `w5_I0`, `P = 48`)

**Claim.** For the primary 5-position wave $I_0 = [9, 6, 3, 2, 3, 6, 9, 12, 15, 16, 15, 12]$ at exact pair period $P = 48$ ($24$ frames, no complement symmetry assumed on the free strip), imposing the exact 4-bit pinned boundary $(f_m, F_m, b_{m+1}, H_{m+1})$ at column $m$ (`AGENT_GAP_REVIEW.md` §2) restricts the immediate neighbor $p_{m-1}[t]$ on any free-left strip of width `free = 8` as follows:

1. **Odd pin ($m \equiv 1 \pmod 2$):** $p_{m-1}[t]$ equals the wave value at all $t \notin \{13, 37\}$, and at $t \in \{13, 37\}$ lies strictly in the $\pm 9$ carry-absorption pair $\{6, 15\}$ (at $t=13$) and $\{12, 3\}$ (at $t=37$).
   - **Certificate:** Single zero-prelock disjunction query `checkpoints/w5_pin1_4bit_zero_prelock_free8.smt2` returns `UNSAT` (`11.14s`) with positive control `true_wave = SAT`. (`free = 6` is `SAT` in `1.72s`, so `free = 8` is sharp.)
   - **Complement asymmetry:** `single_t13_only` ($p_{m-1}[13] = 15$, $p_{m-1}[37] = 12$) is `SAT` through `free = 10` (`free = 11` `unknown` at 45s).
2. **Even pin ($m \equiv 0 \pmod 2$):** Adding $(f_m, F_m)$ collapses the 14 non-wave slices of the 2-bit relaxation to **6 pure $\pm 9$ slices**, eliminating the $q = 14$ birth alias at $t = 11$ and all of $t \in \{11..14, 35..38\}$:
   $$p_{m-1}[t] \in \begin{cases} \{8, 17\} & t = 5, \\ \{10, 1\} & t = 6, \\ \{13, 4\} & t = 7, \\ \{10, 1\} & t = 29, \\ \{8, 17\} & t = 30, \\ \{5, 14\} & t = 31, \\ \{\text{wave}\} & \text{all other } t. \end{cases}$$
   - **Certificates:** Single zero-prelock disjunction queries `checkpoints/w5_pin0_4bit_zero_prelock_free6.smt2` (`UNSAT`, `1.92s`) and `checkpoints/w5_pin0_4bit_zero_prelock_free8.smt2` (`UNSAT`, `8.90s`), both with positive control `true_wave = SAT`.
   - **Settled previous unknown (`pin = 2, free = 8, t = 3`):** `UNSAT` (`4.54s`, zero prelocks).
   - **Half-period subset anatomy at `free = 8` (locking $t \in \{29, 30, 31\}$ to wave):** subsets $[6]$, $[7]$, and $[5, 6, 7]$ are `UNSAT` (`1.23–2.05s`); subsets $[5]$, $[5, 6]$, $[5, 7]$, and $[6, 7]$ are `SAT` (`2.19–16.19s`).

---

## Theorem 3 (Zero-Padding Lemma & Brand-New Class-I All-Width Exclusion: `L12_9wave_P24`)

**Lemma (Exact Zero-Padding, `AGENT_GAP_REVIEW.md` §2).** Let $p_0, \dots, p_{n-1}, p_n$ be any physical `GS`-alternating mirror-sum strip starting at $p_0 = 17$ with $f_{-1} = F_{-1} = 0$, $q_0 = 8$, and $b_0 = 1, H_0 = 0$. Prepending arbitrarily many columns of $0$ to the left of $p_0 = 17$ satisfies all local growth-and-stay strip equations identically for every $(b_1, H_1) \in \{0, 1\}^2$:
- In the growth step, $p_0 = 17$ outputs $b_0 = 1$ and $d_{\mathrm{lo},0} = 7$. The adjacent zero column $p_{-1} = 0$ outputs $f_{-1} = 0, d_{\mathrm{lo},-1} = 0$, $b_{-1} = \lfloor (0 + 1)/10 \rfloor = 0$, and $d_{\mathrm{hi},-1} = (0 + 1) \bmod 10 = 1$. Hence $q_0 = d_{\mathrm{lo},0} + d_{\mathrm{hi},-1} = 7 + 1 = 8$ is preserved verbatim, while $q_{-1} = 0 + 0 = 0$ and all earlier zeros have $q_j = 0$.
- In the stay step, $q_0 = 8$ outputs $H_0 = \lfloor (8 + H_1)/10 \rfloor = 0$ for both $H_1 \in \{0, 1\}$, so $g_{-1} = h_{-1} = 0$ and $p'_{-1} = 0$ (and all earlier columns stay $0$).

Consequently, if a free-left strip theorem proves exact 4-bit rigidity at width `free` for every spatial pin of a periodic wave $W$ (so any column to the left of the pin is forced to equal $W$), then **no physical prefix of ANY width $n \ge 1$** (including $1 \le n < \text{free}$, by zero-padding to width `free`) can attach to $W$ at that period, since $W$ does not contain the constant-17 column $p_0[t] \equiv 17$.

**Theorem 3 (`L12_9wave_P24`, $L = 12, P = 24$ pairs = 12 frames).** Let
$$I_0 = [9, 5, 14, 12, 12, 15, \; 9, 13, 4, 6, 6, 3], \qquad \sum I_0 = 108 \equiv 0 \pmod 9.$$
No finite physical prefix starting at $p_0 = 17$ of **any width $n \ge 1$** can attach to $I_0$ at exact pair period $P = 24$ (at any of its 12 spatial phases).

**Proof (`experiments/close_m6_and_certify_smt2.py`, `evidence/m6_and_L12_9wave_cert.json`).**
1. Exact ring evolution verifies minimal pair period $P = 24$ and half-period complement symmetry ($I_t[k+6] = 18 - I_t[k] = I_{t+12}[k]$).
2. For all **12/12 spatial pins** (`pin = 0..11`, checked independently without invoking symmetry), the exact 4-bit free-left strip (`free = 6` on odd pins, `free = 8` on even pins) passes positive control (`true_wave = SAT`) and returns `UNSAT` (`0.71–4.27s`) for the single zero-prelock disjunction $\bigvee_{t=0}^{23} (p_{m-1}[t] \neq I_t[m-1])$ (SMT-LIB2 certificates `checkpoints/L12_9wave_P24_pin0_free8.smt2`, `checkpoints/L12_9wave_P24_pin1_free6.smt2`).
3. By backward spatial induction (all 12 pins are rigid), any physical strip of width $n \ge 8$ would force $p_0[t] = I_t[k]$ for all $t$, impossible since no column of `L12_9wave_P24` is identically 17.
4. For $1 \le n \le 7$, impossibility follows **both** from the Zero-Padding Lemma above **and** from an independent direct physical Z3 check (`84/84 UNSAT` across $n \in \{1..7\} \times \text{pin} \in \{0..11\}$). $\square$

---

## Theorem 4 (Exact Forward Cut State, Algebraic Cut Laws, and Local-Abstraction No-Go at `P = 48`)

1. **Exact 3-Column 4-Cycle at `P = 48` (`checkpoints/left3_4cycle_P48_cert.smt2`).** On any period-48 physical `GS` strip starting at $p_0[t] \equiv 17$ (with arbitrary right carries $b_3[t], H_3[t]$), any deviation on columns $(0, 1, 2)$ from the 4-cycle
   $$(17, 13, 14) \to (17, 5, 0) \to (17, 6, 11) \to (17, 8, 17)$$
   is `UNSAT` (`4.54s`, positive control `SAT`).
2. **Forced Cut $S_2$ and All-Period ($P = 4m$) Column-3 Core.** At cut $j = 2$, write the exact minimal 160-state/slice cut tuple $C_j(t) = (d_{\mathrm{hi},j}(t), f_j(t), b_{j+1}(t), F_j(t), H_{j+1}(t)) \in \{0..9\} \times \{0,1\}^4$. The 3-column 4-cycle uniquely forces $f_2 = (1,0,1,1)$, $F_2 = (1,0,0,1)$, and **$H_3 = (1,0,0,1)$**; only $b_3(t) \in \{0,1\}$ remains free, with $d_{\mathrm{hi},2}(t) = (4, 0, 1, 7)_{t \bmod 4} + b_3(t)$. Pruning the 76-node 4-phase directed graph on $(t \bmod 4, p_3)$ restricts $p_3$ for **every period $P = 4m$** (including $P = 48$) to the exact core:
   - $k = 0$: $\{4, 5, 6, 7, 8, 13, 14, 15, 16\}$ (`9/19`, $|C_3| = 32/160$),
   - $k = 1$: $\{0, 1, 2, 3, 4, 5, 6, 7, 8\}$ (`9/19`, strictly $\le 8$, $|C_3| = 24/160$),
   - $k = 2$: $\{0, 2, 4, 5, 6, 7, 9, 11, 13, 14, 15, 16\}$ (`12/19`, $|C_3| = 31/160$),
   - $k = 3$: $\{3, 4, 5, 8, 12, 13, 14, 17, 18\}$ (`9/19`, $|C_3| = 32/160$).
3. **Exact All-Width Cut Conservation Laws (Verified 48/48 on `w5_I0`).** Defining $\Sigma_j[t] = \sum_{i=0}^{j} p_i[t]$ and $A_j[t] = \sum_{i=0}^{j} (-1)^i p_i[t]$:
   - **Mod 9:** $\Sigma_j[t+1] \equiv 4\Sigma_j[t] - 2u_j[t] - F_j[t] + H_{j+1}[t] \pmod 9$, giving the exact boundary-only period-48 invariant $\Phi_9(S_j) = \sum_{t=0}^{47} 4^{47-t}(2u_j[t] + F_j[t] - H_{j+1}[t]) \equiv 0 \pmod 9$ (both source and `w5_I0` give $\Phi_9 = 0$).
   - **Mod 11:** All interior carries cancel identically modulo 11, yielding $A_j[t+1] \equiv (-1)^j (2u_j[t] + F_j[t] + H_{j+1}[t]) \pmod{11}$ (no obstruction on `w5_I0` since $\sum (-1)^i I_0[i] = 0$).
   - **Mod 2:** $p_j[t+1] \equiv F_{j-1}[t] + H_{j+1}[t] \pmod 2$ at every cell $(t, j)$.
4. **Local-Window Inductive Separator No-Go.** Exact BFS on the minimal cut automaton $C_j(t)$ shows that the $k = 1$ single-slice abstraction reaches $156/160$ states in 3 steps (hitting all $576/576$ wave slices), and the $k = 2$ consecutive-slice window abstraction reaches $12,300/25,600$ states in 5–6 steps (hitting all $96/96$ wave 2-slice targets, with first hit at step 1–2). Thus no 1-slice or 2-slice local abstraction can separate $S_2^*$ from `w5_I0`.

---

## Theorem 5 (Physical Attachment & Bridge Exclusion for All 1,144 `GSGSGSGS` Exterior States)

**Claim.** All **1,144** cut states of the three Base-10 `GSGSGSGS` exterior SCCs from `2026-12-15_2207_settle-196` (20 states in SCC 0, 20 in SCC 1, and **1,104** in SCC 2) attach to physical $p_0 = 17$ with verified forward and reverse carries (and verified 8-step decimal integer reverse-and-add replay on representative attached prefixes of every SCC). Encoding all 1,144 states simultaneously via their 32-bit packed cut signatures (compressing to 1,058 distinct 16-bit carry tuples) against exact 4-bit pinned wave interfaces with zero prelocks gives complete bridge exclusions across **all spatial phases and all 4-pair time shifts**:

| Target Wave | Period `P` | Proven `UNSAT` Bridge Widths `M` (0 unknowns) | Remaining Open / `unknown` |
|---|---:|---|---|
| **PRIMARY `w5_I0`** | 48 | **`M = 0..6` (`48/48` Z3 + `M = 0`)** | `M = 7`: `3/8 UNSAT, 5/8 unknown` (45s) |
| `w2_C33` | 12 | **`M = 0..5` (`40/40` Z3 + `M = 0`)** | `M >= 6` untested |
| `L4_2_10` | 8 | **`M = 0..4` (`32/32` Z3 + `M = 0`)** | `M = 5`: `5/8 UNSAT, 3/8 unknown` (30s) |
| `w7_A` | 32 | **`M = 0..3` (`24/24` Z3 + `M = 0`)** | `M >= 4` untested |
| `L12_birth_P24` (seam-birth) | 24 | **`M = 0..3` (`48/48` Z3 + `M = 0`)** | `M >= 4` untested (direct phys `n = 3..9` `84/84 UNSAT`) |
| `L8_birth_P48_s72` (seam-birth) | 48 | **`M = 0..3` (`24/24` Z3 + `M = 0`)** | `M >= 4` untested |

SMT-LIB2 certificates for the simultaneous 1,144-state encoding on `PRIMARY w5_I0`: `checkpoints/bridge_1144_w5_M4_wo0_tsh0.smt2` (`UNSAT`, `6.78s`) and `checkpoints/bridge_1144_w5_M6_wo0_tsh1.smt2` (`UNSAT`, `27.91s`).
