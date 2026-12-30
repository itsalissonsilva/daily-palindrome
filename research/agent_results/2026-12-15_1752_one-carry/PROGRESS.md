# Progress Log — One-Carry Folded-Word Investigation

**Run folder:** `research/agent_results/2026-12-15_1752_one-carry/`\
**Started (São Paulo, UTC-3):** 2026-12-15 17:52\
**Target:** Prove or identify the decisive obstruction for $\forall t \ge 1999,\ \exists i,\ p_i(x_t) \ge 10$ on the decimal 196 orbit via inductive regular languages on whole ordered folded rows.

---

## Milestone 1 — Exact Folded-Word Transducer $T$ & Three-Check Safety Engine (DONE)

- **Code:** [folded_automata.py](experiments/folded_automata.py), [test_transducer.py](experiments/test_transducer.py)
- **Evidence:** [transducer_verification.json](evidence/transducer_verification.json)
- **Alphabet & Encoding:** Outside-to-center mirror sums over 30-symbol alphabet (`0..18` pairs, `19 = E` even center, `20..29 = O(0)..O(18)` odd center), enforcing positive outer sum $p_0 \ge 1$ and width $W \ge 1$.
- **Exact Transducer $T$:**
  - **46 states** (`START`, 4 non-growth `NG(a,b)`, 40 growth `GR(a,b,s)`, `ACCEPT`), **872 interior pair-to-pair edges**, **251 terminating center edges** (1123 total).
  - *Prior-art comparison:* Exact structural match to `P196.Agent107FoldedTransducer` (46 states, 872 edges, 251 terminating rows).
  - **Unambiguity & Exactness (paper proof + finite checks):** For every legal folded word $w \in \mathcal{W}$, forward carry recurrence $c_0=0, c_{j+1} = \lfloor (p_j+c_j)/10 \rfloor$ uniquely determines the growth bit $g=c_W$, every low/high carry pair $(c_i, c_{W-i})$, and every pending high output digit $y_{W-i}$, so $T$ has **exactly one** accepting path on every legal word, emitting $\operatorname{enc}(T(n))$.
  - **Verified computationally:** 0 errors and unique accepting paths on all integers $1 \le n \le 50{,}000$, 46 edge cases (widths 1 & 2, trailing zeros, long runs of 9, `Special` rows, depth-13 Case II seed), and the entire 196 orbit $x_0 \dots x_{2611}$ (up to 1,099 digits).
- **Exact All-Width Product-Reachability Theorems Verified (Python exact BFS over complete DFAs):**
  - $T(\text{Special}) \subseteq F$ (92 reachable product states) — all-width automaton verification of `Continuum.decimal_special_next_free`.
  - $T(\mathcal{W}) \subseteq \mathcal{W}$ (45 reachable product states).
  - $T(n \equiv r \bmod 9) \subseteq (T(n) \equiv 2r \bmod 9)$ for all $r \in \{0..8\}$.
  - $T(\text{odd\_div11}) \subseteq \text{odd\_div11}$ (14-state minimal DFA; 485 reachable product states; checked on $x_3 \dots x_{2612}$).
- **Initial Preimage & Baseline Check:**
  - Baseline $L = \mathcal{W} \setminus F$ (5 states): $x_{1999} \in L$ (PASS), $L \cap F = \emptyset$ (PASS), $T(L) \subseteq L$ (FAIL, shortest counterexample `O10 -> 1 E`, concrete witness `5 -> 10 -> 11`).
  - Exact $T^{-1}(F)$ has a **28-state** minimal complete DFA (verified against direct integer addition for all $n = 1..20{,}000$).

---

## Milestone 2 — Exact Preimage Hierarchy $T^{-k}(F)$, Forward Images $T^d(\mathcal{W})$, & Step-2609 Diagnostic (IN PROGRESS)

- Running [preimage_hierarchy.py](experiments/preimage_hierarchy.py) to compute exact minimal DFAs for $B_k = T^{-k}(F)$, $U_k = \bigcup_{j \le k} B_j$, $R_d = T^d(\mathcal{W})$, SCC structures, shortest new escape words, closure failures, and exact membership of the step-2609 reordered control.

### Milestone 2 Results (DONE — [preimage_hierarchy.json](evidence/preimage_hierarchy.json))

| Depth $k$ | Minimal DFA $\|B_k\|$ ($T^{-k}F$) | Cumulative $\|U_k\|$ | New $\|B_k \setminus U_{k-1}\|$ | Top Live SCC Sizes in $B_k$ | Shortest New Escape Word (Int) |
|---:|---:|---:|---:|---|---|
| 0 | 4 | 4 | 4 | `[1]` | `O2` (`1`) |
| 1 | 28 | 31 | 29 | `[20, 5]` | `O10` (`5`) |
| 2 | 397 | 500 | 439 | `[209, 81, 75, 28]` | `1 O16` (`180`) |
| 3 | 5,735 | 7,656 | 6,426 | `[2203, 938, 777, 644, 386]` | `2 O16` (`280`) |
| 4 | 43,923 | *(skipped >8k)* | *(skipped)* | `[10107, 7961, 4633, 3870, 3032]` | *(nonempty; `O2` in $B_4$)* |

- **Exact Forward Reachability $R_d = T^d(\mathcal{W})$:**
  - $R_1 = T(\mathcal{W})$ has **450** minimal DFA states (strict subset of $\mathcal{W}$); $R_1 \cap F$ has **144** states (shortest `O4`, from `2+2=4`).
  - $R_2 = T^2(\mathcal{W})$ exceeded the 150,000-subset determinization cap.
- **Step-2609 Reordered Control (`z_2609`):**
  - Lies in $R_1$, avoids $B_0, B_1, B_2, B_3, B_4$, and has **0 hits to $F$ in 50 forward steps**.
  - At offset 2 (`G = -122`), it still has **350 columns with $p_i \ge 10$** (`max p = 15`), and rebounds to `G = +51,836` (`588` carries) on offset 3.
- **196 Orbit Verification ($t = 0..2612$):** Avoids all $B_0 \dots B_4$ and belongs to $R_1$ for all $t \ge 1$.
- **Direct All-Width MILP Early Findings (running in `ice_dfa_learner.py`):**
  - **$K = 1$ interior state (3-state complete DFA):** **INFEASIBLE** (0.17s) for *any* nonempty closed safe $L \subseteq \mathcal{W} \setminus F$.
  - **$K = 2$ interior states (4-state complete DFA):** **INFEASIBLE** (7.85s) for *any* nonempty closed safe $L \subseteq \mathcal{W} \setminus F$ (not just 196 — *no* base-10 seed has a $K \le 2$ closed safe regular invariant!).

---

## Milestone 3 — Structural Entropy, Factor Saturation, Outer-Only vs Center-Closed, & Mod-6 Probes (DONE)

- **Code:** [structural_analysis.py](experiments/structural_analysis.py), [final_checks.py](experiments/final_checks.py)
- **Evidence:** [structural_analysis.json](evidence/structural_analysis.json), [final_checks.json](evidence/final_checks.json)
- **Topological Entropy $\lambda_{\max}$ & Factor Saturation across $B_k = T^{-k}(F)$:**
  - $B_0 = F$ (4 st): $\lambda_{\max} = 10.000$ ($H/\log 19 = 0.7820$), 1g `10/19`, 2g `100/361`, 3g `1,000/6,859`, self-loops `0..9`.
  - $B_1$ (28 st): $\lambda_{\max} = 12.4059$ ($0.8552$), 1g **`19/19`**, 2g `209/361`, 3g `2,715/6,859`, self-loops `{0..4, 9..13}`.
  - $B_2$ (397 st): $\lambda_{\max} = 12.3312$ ($0.8532$), 1g `19/19`, 2g **`361/361`**, 3g `5,519/6,859`, self-loops `{0..2, 5, 6, 9..11, 14, 15}`.
  - $B_3$ (5,735 st): $\lambda_{\max} = 12.2987$ ($0.8523$), 1g `19/19`, 2g `361/361`, 3g **`6,858/6,859`** (missing ONLY `(18, 18, 18)`!), self-loops `{0, 1, 3, 5, 7, 9, 10, 12, 14, 16}`.
  - $B_4$ (43,923 st): self-loops `{0, 5..9, 14..17}`, AND **contains `(18, 18, 18)`** (witness `18 1 2 0 2 1 9 4 5 9 0 13 18 18 18 O4`, int `9120219459099992999400000000009`, exact $F$-depth 4). Thus **$U_4$ covers all 6,859/6,859 3-grams and every symbol `0..17` self-loops by $B_4$** (only `18` never self-loops in any $B_k$).
  - $R_1 = T(\mathcal{W})$ (450 st): $\lambda_{\max} = 18.7814$ ($0.9961$), all 3-grams covered.
- **Outer-Only vs Exact Center-Closed Preimages:**
  - $k = 1$: exact 28 st ($\lambda = 12.405946$) vs outer-only 28 st ($\lambda = 12.405946$), shortest center-killed spurious word `O6`.
  - $k = 2$: exact 397 st ($\lambda = 12.331206$) vs nested outer-only 402 st ($\lambda = 12.331319$), shortest center-killed spurious word `O4`.
  - Center closing changes topological entropy by $< 0.0002$; the exponential state blowup is an intrinsic interior carry-alignment phenomenon.
- **Structured Mod-6 & Block-$k$ Closure Failures:**
  - Mod-6 `W\F + mod9 + D11` (201 st/phase), `W\U1 + mod9 + D11` (2,874 st/phase), `(W\U1) ∩ R1 + mod9 + D11` (68,096 st/phase), `W\U2 + mod9 + D11` (49,207 st/phase): ALL fail exact all-width closure at EVERY phase.
  - Block-2 `W\U1` (32 st): fails at `1 O16 --T^2--> 7 O4`; Block-3 `W\U2` (501 st): fails at `2 O16 --T^3--> 2 6 E`.

---

## Milestone 4 — Exact Synthesis & Bounded-State No-Go Proofs (DONE)

- **Code:** [ice_dfa_learner.py](experiments/ice_dfa_learner.py), [anchor1999_k3_and_b4.py](experiments/anchor1999_k3_and_b4.py), [deep_obstructions.py](experiments/deep_obstructions.py)
- **Evidence:** [ice_dfa_synthesis.json](evidence/ice_dfa_synthesis.json), [anchor1999_k3_nogo.json](evidence/anchor1999_k3_nogo.json), [deep_obstructions.json](evidence/deep_obstructions.json)
- **Direct All-Width MILP (ALL base-10 seeds, no $196 \in L$ assumed):**
  - $K = 1$ (0.34s) & $K = 2$ (8.76s) interior states: **PROVEN INFEASIBLE** (no nonempty closed safe $L \subseteq \mathcal{W} \setminus F$ exists for *any* seed).
- **Exact ICE-CEGAR UNSAT + Verified MUS (all re-verified without symmetry breaking):**
  - $P = 1$ on $x_0 \dots x_{24}$: **UNSAT for $K \le 4$** (MUS: $K=2$: 2 pos + 1 neg; $K=3$: 2 pos `{x_5, x_23}` + 3 neg `O10, 3 O10, 9 O10`; $K=4$: 25 pos + 28 neg).
  - $P = 1$ on tail anchor $x_{1999}$: **UNSAT for $K \le 2$** (MUS: 1 pos `x_1999` + 9 neg `10E..18E`), yielding a **6-line pure hand proof** valid for **ALL Block-$k$ ($k \ge 1$) and ALL Period-$P$ ($P \ge 1$)** simultaneously!
  - Mod-6 ($P = 6$): **UNSAT for $K \le 3$** on $x_0 \dots x_{41}$ and **$K \le 2$** on $x_{1999} \dots x_{2004}$.
- **100% Solver-Free Elementary Myhill–Nerode Clique Lower Bounds (all pairs independently re-verified):**
  - Single DFA ($P = 1$, anchored at $x_0$): **$\ge 33$ interior states** (528 verified pairs).
  - Mod-6 Periodic Family ($P = 6$): **$\ge 72$ total interior states** across the 6 DFAs (`12, 13, 11, 12, 12, 12` per phase).
  - Block-$k$ Certificates ($t \equiv 0 \pmod k$): **$\ge 22$** ($k=2$), **$\ge 17$** ($k=3$), **$\ge 16$** ($k=4$), **$\ge 12$** ($k=6$), **$\ge 9$** ($k=12$).

---

## Milestone 5 — Exact $x_{1999}$ Multiset-Permutation No-Go & `18`-Run Persistence Analysis (DONE)

- **Code:** [permutation_and_block_attacks.py](experiments/permutation_and_block_attacks.py)
- **Evidence:** [permutation_nogo.json](evidence/permutation_nogo.json)
- **Eulerian-Flow MILP Multiset-Permutation Attack on $x_{1999} \dots x_{2025}$:**
  - **25 of 27** consecutive 834–845-digit actual 196 rows ($t = 1999 \dots 2025$) admit an exact interior mirror-sum permutation lying in $B_1 = T^{-1}(F)$ (hitting $F$ in 1 step and a palindrome in 2 steps)!
  - In particular, $x_{1999}$ itself (width 834) has an explicit permutation $\tilde{x}_{1999} \in B_1$ with the **exact same mirror-sum multiset, width, center parity `E`, all symmetric moments, and residue $77 \pmod{99}$** whose 1-step image is carry-free and 2-step image is an 835-digit palindrome (`99999999999988998999...`). At $t = 2006$, the permutation even preserves the first **4 outer pairs**.
  - This proves **no commutative / Parikh / histogram / symmetric-moment language (regular or arbitrary) containing $x_{1999}$ can be a closed safe invariant**.
- **Necessary Feature Test (`18`-Runs):** Proved no word in $B_k$ contains `18^{2k+1}`; however, across $x_0 \dots x_{5000}$ the maximum contiguous `18`-run is only `6` (at $t = 2735$) and 227 rows contain zero `18`s, so the 196 anchor cannot sustain this feature.
