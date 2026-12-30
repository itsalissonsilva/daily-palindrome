# Approach 3 — Carry Dynamics

**Status summary:** Established four exact unconditional structural laws (**paper proofs**), a sharp local No-Go theorem ruling out all fixed-width interior pair-sum witness families of width $w \le 3$ (**finite computation**, **refuted**), an exact Parity-Carry Identity revealing massive non-uniformity in 196's interior pair sums ($\chi^2 = 42{,}049$, $\operatorname{Var}[p] = 23.55$ vs. uniform $16.50$), and the anatomy of how delayed palindromes destroy 16+ simultaneous strong witnesses in a single step. No all-time carry-based proof for 196 was obtained (**unresolved**).

> **Verification note:** Lean verification of drafted files [`lean/Line3CarryWitnesses.lean`](lean/Line3CarryWitnesses.lean) and [`lean/Line3BlockNoGo.lean`](lean/Line3BlockNoGo.lean) was dropped per user instruction to prioritize exhaustive mathematical exploration. All new results below are labeled **paper proof**, **finite computation**, **refuted**, or **unresolved** (only pre-existing `formal/Continuum/*` theorems are *Lean-checked*).

---

## 1. Exact Structural Theorems (**paper proofs**, new)

### Theorem 3.1 — Exact 8-Prefix Overflow Palindrome Classification
If $z = T(y)$ is a Case II (`Special`, overflow) palindrome of length $\ge 4$, then $y$ has carry chain $c_0 = 0, c_1 = 1$, $p_i(y) = 11 c_{i+1}$, and $z_i = c_i + c_{i+1}$. Therefore, the first four digits of $z$ must belong to the exact 8-element set:
$$\{1100,\; 1101,\; 1111,\; 1112,\; 1210,\; 1211,\; 1221,\; 1222\}.$$
Consequently, **10 of the 18** prefixes marked `leadone` in `taco-jpg/p196-algorithm`'s `prefix4_status.csv` (`1102, 1110, 1120, 1121, 1122, 1200, 1201, 1202, 1212, 1220`) can **never** arise from an overflow palindrome and must satisfy $\operatorname{Free}(y)$.

### Theorem 3.2 — Exact 2-Step `Special` Predecessor SFT (`101`-Free Symmetric Carry Chain)
Let $x > 0$ have length $L$, $y = T(x)$, and suppose $z = T(y)$ is a Case II (`Special`) palindrome. Then:
1. $x \to y$ is **non-overflowing** ($c_L(x) = 0$, so $L_y = L$), every digit of $y$ belongs to $\{0, 5, 6\}$ with $y_0 = 5$ and $y_{L-1} = 6$, and $11 \mid S(y)$, $2 \mid C(y)$, $S(z) = 2 C(y)$.
2. The carry chain $(c_0, c_1, \dots, c_L)$ of $x \to y$ satisfies:
   - Boundary pinning: $c_0 = 0,\; c_1 = c_L = 0,\; c_2 = c_{L-1} = 1$,
   - **Palindromic symmetry:** $c_{i+1} = c_{L-i}$ for all $0 \le i < L$,
   - **Forbidden factor:** `101` never occurs in $(c_0, \dots, c_L)$,
   - **Unique pair-sum decoding:** every $p_i(x)$ is uniquely determined by $(c_i, c_{i+1}, c_{i+2})$:
     $$000 \mapsto 0,\quad 001/100 \mapsto 5,\quad 010 \mapsto 10,\quad 011/110 \mapsto 15,\quad 111 \mapsto 9.$$
   - Conversely, $p_i(y) = 11 \iff c_i \ne c_{i+2}$ and $p_i(y) = 0 \iff c_i = c_{i+2}$.

Verified with **0 mismatches** across all 119 two-step `Special` inputs in $x \in [1, 200{,}000]$; the number of $k$-column SFT prefixes matches `|preds(Special_y)|` identically for $k = 2..8$: `2, 3, 5, 9, 16, 28, 49` (**finite computation**). Directly eliminates 3 more `leadone` prefixes (`1100, 1101, 1221`) in 2 steps and enables tiny Case II closures for `1222`, `1211`, and `1112` (see `02-backward.md`).

### Theorem 3.3 — Exact Contiguous Block Transition Law & Unconditional $k$-Step Witnesses
For any $n > 0$ of length $L$ and any contiguous interior block $B = (p_i, \dots, p_{i+w-1})$ with $i + w \le L$, the next pair-sum block in $T(n)$ is completely determined by $(B, a, b, g)$, where $a = c_i$, $b = c_{L-i-w}$, and $g = c_L$ (output width $w$ if $g = 0$; output width $w - 1$ at offset $i + 1$ if $g = 1$). Validated with 0 mismatches across $n = 100..49{,}999$ for $w = 1, 2, 3$.

Using the exact fact that $g = 1 \implies \neg\operatorname{Special}(T(n))$ (by Theorem 3.2(1)):
- **Clean algebraic two-column strong witness theorem (**paper proof**):** Let $W = \{6, 7, 8, 16, 17, 18\}$. If any adjacent mirrored pair sums satisfy $p_i, p_{i+1} \in W$, then $T^2(n)$ is **never** a palindrome (unconditionally across all widths, both $g \in \{0, 1\}$, and all carries: since $y_i, y_{i+1}, y_{L-1-i} \ge 6$, we obtain $p'_i \ge 12$ when $g = 0$ and $p'_{i+1} \ge 12$ when $g = 1$, killing both `Free` and `Special`).
- **Complete witness census (**finite computation**):**
  - Unconditional 2-step witnesses: **0/19** ($w = 1$), **148/361** ($w = 2$, containing all 36 blocks of $W \times W$), **4,134/6,859** ($w = 3$).
  - Unconditional 3-step witnesses: **1,287/6,859** ($w = 3$).

### Theorem 3.4 — Exact Parity-Carry Identity & Non-Uniformity of 196's Interior (**paper proof** + **finite computation**, new)
On every non-overflowing step ($g = 0$), for every column $i \in \{0, \dots, L-1\}$:
$$p_i(T(n)) \text{ is odd} \;\iff\; c_i(n) \ne c_{L-1-i}(n), \qquad p_i(T(n)) \text{ is even} \;\iff\; c_i(n) = c_{L-1-i}(n).$$
*(Proof: When $c_i = c_{L-1-i}$, $y_i = y_{L-1-i}$ so $p'_i = 2 y_i$ is even; when $c_i \ne c_{L-1-i}$, $\{y_i, y_{L-1-i}\}$ is $\{u, u+1\}$ for $u \le 8$ or $\{9, 0\}$, whose sum is $2u + 1$ or $9$, always odd.)*

**Consequence for Ando (2026):** Because ~58.9% of 196 steps have $g = 0$, the output digits at mirrored columns are strongly coupled rather than independent uniform. Across 234,639 half-columns of 196 ($t = 100..1499$):
- $g = 1$ fraction $= 0.4107$; $E[p] = 9.0042$;
- **$\operatorname{Var}[p] = 23.5452$** vs. uniform independent prediction $16.5000$ (+42.7% variance excess!);
- **Adjacent pair-sum correlation $= +0.12626$**;
- **$\chi^2 = 42{,}049.44$** ($\mathrm{df} = 18$) against uniform digits: $p = 0$ and $p = 18$ occur at $3.2\text{--}3.3\%$ (over **3.2×** the uniform $1\%$), and $p = 9$ spikes to $10.4\%$ because both $(4, 5)$ and $(9, 0)$ map to $9$.

---

## 2. Local Interior No-Go Theorems & Delayed-Hit Collapse Anatomy (**finite computation**, **refuted**, new)

### Result 3.5 — Complete Width-2 and Width-3 Interior No-Go Theorems
- **Width 1:** All **19/19** pair sums occur inside verified non-Lychrel integers.
- **Width 2:** All **361/361** width-2 pair-sum blocks occur inside verified non-Lychrel integers, covered by a compact witness list of **138 seeds** ($\max n = 11{,}696$, $\max d = 16$, sum of hit steps $= 386$; saved in `evidence/w2_lean_cover.json`).
- **Width 3:** All **6,859/6,859** width-3 pair-sum blocks occur inside verified non-Lychrel integers.
- **Consequence:** **No** nonempty family $\mathcal{F} \subseteq \{0..18\}^w$ ($w \le 3$) of interior pair-sum blocks can be both closed under $T$ and palindrome-safe.
- **Extreme wide-block healability test:** Even **15-column interior blocks ripped directly from 196** (`196_t100_w12` heals at $d = 5$; `196_t200_w15` heals at $d = 25$), as well as `(6, 16)^5` ($d = 3$), `(7, 17)^5` ($d = 8$), `(8, 18)^5` ($d = 8$), `17^8` ($d = 5$), and `18^6` ($d = 11$), all heal into palindromes under simple boundary wrappings. Only `18^w` ($w \ge 10$, and bare `9^w` for $w = 4..20$) resisted 500 random wrappings (and 1,000 steps for `9999`), because $f(9) = (18 + 1) \bmod 10 = 9$ is a fixed point of the uniform-core map.

### Result 3.6 — Anatomy of Simultaneous Witness Death in Hard Delayed Palindromes
- **`89` ($d = 24$):** Carries 6 $W \times W$ witnesses at $t = 20$ ($d - 4$), then wipes them out via a 9-chain carry cascade (`max9 = 4`, `nines = 6`) at $t = 22 \to 23$.
- **`1186060307891929990` ($d = 261$, $L = 119$) & `1000206827388999999095750` ($d = 293$, $L = 132$):** Do **not** even need long 9-chains! At $d - 3$ (`t = 258`, $L = 118$), `1186060307891929990` has **16 $W \times W$ witnesses**, `ge10 = 58`, `asym = 56`, `max9 = 2`. In **one step** ($t = 258 \to 259$), its pair sums (`6` appearing 30 times, `10` twenty times, `12`/`14` twelve times each) map into `{0..4, 10..14}` (`WW = 0`, `ge10 = 64`, `g = 1`), and at $t = 259 \to 260$ all 64 `ge10` columns collapse simultaneously to `ge10 = 0` (`Free`), hitting a 119-digit palindrome at $t = 261$.
- **Comparison with `196`:** In $t \in [100, 500]$, `196` has `min_ge10 = 15` (at $t = 136$), `min_non011 = 39` ($t = 100$), `min_WW = 0` ($t = 103$, last zero in $t < 2000$ at $t = 247$), `max_9run = 5` ($t = 500$).

---

## 3. Supporting Files & Smallest Remaining Proof Obligation

- **Supporting files:**
  - `experiments/phase2_all_three_probes.py`, `experiments/line3_carries_probe.py`, `experiments/phase3_deep_dive.py` → `evidence/w2_lean_cover.json`, `evidence/w2_nogo_cover.json`
  - `experiments/explore_special_branch.py`, `experiments/explore_deep_frontiers.py`, `experiments/explore_special_ceiling_and_cycles.py`, `experiments/explore_center_and_global_frontier.py`, `experiments/explore_three_stones.py`
  - `lean/Line3CarryWitnesses.lean`, `lean/Line3BlockNoGo.lean` (drafted Lean 4 formalizations; **not Lean-checked**).
- **Smallest remaining proof obligation:** Since every finite-width local motif ($w \le 3$, and even 15-column interior slices of 196) is healable and high-energy/high-witness 131-digit states still collapse in 2–3 steps, a Carry Dynamics resolution of 196 must either (a) discover a non-local carry invariant preserved specifically by 196's orbit (breaking Ando's Wall W2), or (b) prove a deterministic multi-step repulsion law incompatible with 196's actual outer+interior coupling.
