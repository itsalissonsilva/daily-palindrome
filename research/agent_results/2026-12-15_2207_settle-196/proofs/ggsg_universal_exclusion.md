# Universal Exact-Center Exclusion of the `GGSG` Growth Schedule for All Carry-Free Rows $F$

## Theorem (`Continuum.GGSGExclusion.decimal_ggsg_empty_F`)

Let $T(n) = n + \operatorname{reverse}_{10}(n)$ and $x_k = T^k(n)$ for any positive integer $n > 0$.
Suppose the four consecutive additions $x_0 \to x_1 \to x_2 \to x_3 \to x_4$ follow the width-growth schedule
$$(G, S, G, G) \quad \text{(oldest to newest; }\texttt{GGSG}\text{ newest-first)},$$
meaning:
$$\operatorname{width}(x_1) = \operatorname{width}(x_0) + 1,\quad \operatorname{width}(x_2) = \operatorname{width}(x_1),\quad \operatorname{width}(x_3) = \operatorname{width}(x_2) + 1,\quad \operatorname{width}(x_4) = \operatorname{width}(x_3) + 1.$$
Then $x_4$ **cannot** be carry-free:
$$\neg \operatorname{Free}(\operatorname{row}(x_4)).$$

**Scope & strength:**
- Applies to **all** positive integers $n$ of **every** width and **both** even and odd parities.
- Applies to **all** carry-free terminal rows $F$ (not restricted to flat rows $Q_W$).
- Does **not** require `First` (holds even if earlier rows $x_0, x_1, x_2, x_3$ visited $F$).
- Strictly stronger than outer-prefix exclusion: `GGSG` survives relaxed outer-prefix inversion to **arbitrary length** $L$ (with an exact 12-state terminal-$F$ DFA of spectral radius $\lambda = 1.0$, forcing the terminal prefix of $x_4$ into the two infinite rays $(1, 0, 9, 9, 9, \dots)$ or $(1, 1, 0, 0, 0, \dots)$), and `GGSG` is live on arbitrary (non-$F$) targets $\mathcal{W}$ (2,603 even / 3,593 odd states). The obstruction is purely an **exact-center** contradiction on $F$.

---

## Complete Proof

Let $W_k = \operatorname{width}(x_k)$ for $k = 0, 1, 2, 3, 4$, and let $r_3, r_2, r_1, r_0$ be the four decimal addition runs (`Continuum.RA.real_run`) corresponding to $x_0 \xrightarrow{G} x_1$, $x_1 \xrightarrow{S} x_2$, $x_2 \xrightarrow{G} x_3$, and $x_3 \xrightarrow{G} x_4$ respectively.

For each column index $k \le W_0$, define the 4-frame stack (`Strip.frame`):
$$S(k) = \bigl(\operatorname{frame}(r_0, k),\ \operatorname{frame}(r_1, k),\ \operatorname{frame}(r_2, k),\ \operatorname{frame}(r_3, k)\bigr),$$
where each frame $(a, b, h)$ records the low incoming carry $a$, the high outgoing carry $b$, and the pending high digit $h$ (with sentinel $h = 10$ for unchanged width $S$).

### Step 1: Closed 52-State Invariant Pool

At $k = 0$, `Strip.entry` fixes the starting stack:
$$S(0) = \bigl((0, 1, 1),\ (0, 1, 1),\ (0, 0, 10),\ (0, 1, 1)\bigr).$$
Assuming $\operatorname{Free}(\operatorname{row}(x_4))$, every mirror sum $q_i = \operatorname{row}(x_4)[i]$ lies in $\{0, \dots, 9\}$ (with $q_0 \ge 1$). For every $0 \le i < W_0$, `Strip.live` applies to all four runs simultaneously, so
$$S(i + 1) \in \operatorname{advance}_4(i, q_i, S(i)).$$

Finite closure from $S(0)$ over all $q \in \{0, \dots, 9\}$ yields a **closed invariant pool $P$ of exactly 52 stacks** (`evidence/ggsg_universal_cert.json`, verified in Lean by `pool_start` and `pool_closed`):
1. For every $q_0 \in \{0, \dots, 9\}$, $\operatorname{advance}_4(0, q_0, S(0)) \subseteq P$. (Only $q_0 = 1$ yields transitions, producing 4 initial stacks.)
2. For every $s \in P$ and every $q \in \{0, \dots, 9\}$, $\operatorname{advance}_4(1, q, s) \subseteq P$.

By induction on $k$, **$S(k) \in P$ for every $1 \le k \le W_0$**.

### Step 2: Frozen Layer-1 Carry Defect

Remarkably, across **all 52 states** $s = (f_0, f_1, f_2, f_3) \in P$, the Layer-1 frame $f_1$ (corresponding to $x_2 \xrightarrow{G} x_3$) is **completely frozen** at the single value:
$$f_1 = (0, 1, 0).$$
In particular, $f_1.\text{low} = 0 \ne 1 = f_1.\text{high}$ for every $s \in P$ (`pool_even_blocked`).

*(Mechanism: at column $0$, $x_3 \xrightarrow{G} x_4 \in F$ forces $p_0(x_3) \ge 10$, while $x_2 \xrightarrow{G} x_3$ forces $p_0(x_3) \le 10$, uniquely pinning $p_0(x_3) = 10$ and $q_0(x_4) = 1$. Then $x_2 \xrightarrow{G} x_3$ with $p_0(x_3) = 10$ forces $p_0(x_2) = 9$, entering column $1$ of Layer 1 with frame $(0, 1, 0)$. Every subsequent column compatible with $q_i(x_4) \le 9$ and the four-layer carry equations keeps Layer 1 locked in $(0, 1, 0)$.)*

### Step 3: Even-Width Terminal $x_4$

Suppose $W_4 = 2m$ is even. Since $W_4 = W_0 + 3$ and $W_0 \ge 1$, we have $W_4 \ge 4$, hence $m \ge 2$.
Then $W_0 = 2m - 3$ and $W_2 = 2m - 2 = 2(m - 1)$.
Setting $k = m - 1$:
- Since $m \ge 2$, we have $1 \le m - 1 \le 2m - 3 = W_0$, so $S(m - 1) \in P$.
- Because $W_2 = 2(m - 1)$ is even, the Layer-1 frame $\operatorname{frame}(r_1, m - 1)$ evaluates both carries at the **same** midpoint $m - 1 = W_2 - (m - 1)$:
  $$f_1.\text{low} = r_1.c(m - 1) = r_1.c(W_2 - (m - 1)) = f_1.\text{high}.$$
This contradicts $f_1 = (0, 1, 0)$ ($0 \ne 1$) on all 52 states of $P$.

### Step 4: Odd-Width Terminal $x_4$

Suppose $W_4 = 2m + 1$ is odd. Then $W_0 = W_4 - 3 = 2m - 2$ is positive and even, so $W_0 \ge 2$ and $m \ge 2$.
The widths are $W_0 = 2(m-1)$, $W_1 = W_2 = 2m - 1$, $W_3 = 2m$, and $W_4 = 2m + 1$.
Setting $k = m - 1$:
- Since $m \ge 2$, we have $1 \le m - 1 \le 2m - 2 = W_0$, so $S(m - 1) = (f_0, f_1, f_2, f_3) \in P$.
- **Layer 3 ($x_0 \xrightarrow{G} x_1$):** Because $W_0 = 2(m-1)$ is even, $f_3.\text{low} = f_3.\text{high}$, and the odd center sum of $x_1$ at column $m-1$ is $p_1 = 2 f_3.h$.
- **Layer 2 ($x_1 \xrightarrow{S} x_2$):** At center $m - 1$, $(p_1 + f_2.\text{low}) / 10 = f_2.\text{high}$ and the odd center sum of $x_2$ is $p_2 = 2 ((p_1 + f_2.\text{low}) \bmod 10)$.
- **Layer 1 ($x_2 \xrightarrow{G} x_3$):** At center $m - 1$, $(p_2 + f_1.\text{low}) / 10 = f_1.\text{high}$ and the innermost pair sum of $x_3$ at column $m-1$ is $u_0 = ((p_2 + f_1.\text{low}) \bmod 10) + f_1.h$.
- **Layer 0 ($x_3 \xrightarrow{G} x_4$):** At column $m - 1$ and midpoint $m$ of even-width $x_3$, let $e_0 = r_0.c(m) \in \{0, 1\}$. Symmetry of $\operatorname{row}(x_3)$ (`row(x_3)[m-1] = row(x_3)[m] = u_0`) and $\operatorname{Free}(\operatorname{row}(x_4))$ require:
  $$(u_0 + e_0) / 10 = f_0.\text{high},\quad ((u_0 + f_0.\text{low}) \bmod 10) + f_0.h < 10,\quad (u_0 + f_0.\text{low}) / 10 = e_0,\quad 2((u_0 + e_0) \bmod 10) < 10.$$

Exhaustive check over all 52 states of $P$ (`pool_odd_blocked` in Lean, independently verified in `experiments/certify_ggsg_empty.py`) shows **0/52** states satisfy these center equations (26 fail $f_3.\text{low} = f_3.\text{high}$, 10 fail Layer 2, 8 fail Layer 1, 8 fail Layer 0). $\blacksquare$

---

## Complete Depth-4 & Depth-5 Universal Schedule Classification for All of $F$

Combining `decimal_ggsg_empty_F` with outer-column bounds and our complete exact-center depth-5 scan (`experiments/fast_exact_settle.py`, `evidence/fast_exact_settle.json`):
- **Depth 4 (16 binary schedules, newest-first):**
  - **4 universally EMPTY for ALL of $F$ (both parities, all widths):**
    - `GGGG` (empty for all $\mathcal{W}$, outer $L=1$)
    - `GSGG` (empty for all $\mathcal{W}$, outer $L=1$)
    - `SSSS` (empty for all $F$, `Continuum.decimal_late_growth`)
    - **`GGSG` (NEW: empty for all $F$, 52-state exact-center proof above)**
  - **12 LIVE for both `F_even` and `F_odd`:** all remaining 12 schedules have explicit verified First-$F$ integer witnesses (`evidence/general_f_analysis.json`).
- **Depth 5 (24 extensions of the 12 live depth-4 schedules):**
  - **3 newly EMPTY (identical for `F_even` and `F_odd`):** `GSSGG`, `SGGGG`, `SGSGG` — all three are already forbidden on $\mathcal{W}$ at outer $L \le 2$.
  - **21/24 LIVE** on both `F_even` and `F_odd`.
