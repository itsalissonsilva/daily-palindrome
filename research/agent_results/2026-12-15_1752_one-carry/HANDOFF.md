# Handoff — One-Carry Folded-Word Regular Invariant Investigation

**Date (São Paulo, UTC-3):** 2026-12-15 17:52\
**Investigator:** Antigravity (autonomous investigation of `research/ONE_CARRY_AGENT_BRIEF.md`)\
**Run folder:** `research/agent_results/2026-12-15_1752_one-carry/`\
**Progress log:** [PROGRESS.md](PROGRESS.md)

---

## 1. Executive Verdict

**Decimal 196 remains unresolved.** Neither a palindrome hit on the 196 orbit nor a checkable inductive regular language $L \subseteq \mathcal{W}$ certifying $\forall t \ge 1999,\ \exists i,\ p_i(x_t) \ge 10$ was found.

**Decisive outcome of the regular-language investigation:**
We built and exhaustively verified an exact 46-state folded-word transducer $T$ and all-width DFA safety/closure engine, computed exact minimal preimage DFAs through $B_4 = T^{-4}(F)$ (`43,923` minimal states), executed exact all-width MILP synthesis and ICE-CEGAR across single DFAs, Mod-6 periodic families, and Block-$k$ certificates, and proved **five distinct, independently checkable obstructions** that sharply delineate why the whole-word regular-invariant approach stalls:

1. **Universal All-Seed Regularity Floor ($K \le 2$, Exact All-Width MILP + Hand Proofs):** No complete DFA with $K \le 2$ interior states ($\le 4$ total states) recognizes *any* nonempty closed safe language $L \subseteq \mathcal{W} \setminus F$ for *any* decimal seed at all (proved unconditionally across all widths by exact MILP in 8.76s). Specifically at the tail anchor $x_{1999}$, we give a **6-line elementary hand proof** ruling out $K \le 2$ simultaneously for *every* Block-$k$ ($k \ge 1$) and *every* Period-$P$ ($P \ge 1$) family.
2. **Large Solver-Free Myhill–Nerode State Lower Bounds (Anchored at $x_0 = 196$):** Using pure Myhill–Nerode prefix separation against verified finite integer orbits to $F$ (zero SAT/MILP trust), any safe closed regular invariant starting at $x_0$ requires **$\ge 33$ interior states** (528 verified clique pairs), any **Mod-6 periodic family** requires **$\ge 72$ total interior states** (`12, 13, 11, 12, 12, 12` per phase; $\ge 11$ in every phase), and any **Block-$k$ certificate** requires **$\ge 22$** ($k=2$), **$\ge 17$** ($k=3$), **$\ge 16$** ($k=4$), **$\ge 12$** ($k=6$), and **$\ge 9$** ($k=12$) interior states. Additionally, exact ICE-CEGAR proves UNSAT (without symmetry breaking) for $K \le 4$ ($P=1$) and $K \le 3$ (Mod-6) with explicit minimal cores (including a **5-line hand proof** for $K \le 3$ from just `{x_5, x_23}` and `{5, 350, 950}`).
3. **Exact Commutative / Multiset / Parikh / Symmetric-Energy No-Go Directly at $x_{1999}$ (Eulerian-Flow MILP):** Using an exact Eulerian-trail MILP over the 28-state DFA $B_1 = T^{-1}(F)$, **25 of 27** consecutive actual 196-orbit rows $x_{1999} \dots x_{2025}$ admit an exact permutation of their interior mirror sums that lands in $F$ in **1 step** and reaches a palindrome in **2 steps**. In particular, $x_{1999}$ itself (width 834) has an explicit 834-digit permutation $\tilde{x}_{1999} \in B_1$ preserving the exact multiset of all 417 mirror sums, width, center parity `E`, all symmetric moments ($S, Q, G, \sum p_i^r$), and exact residue $77 \pmod{99}$ whose 2-step image is an 835-digit palindrome. Thus **no unordered / Parikh / histogram / symmetric-functional language of *any* complexity (regular or non-regular) containing $x_{1999}$ can be a closed safe invariant.**
4. **Intrinsic Interior Entropy & Factor Saturation of $T^{-k}(F)$ (Center Closing Does Not Tame the Blowup):** Exact minimal preimage DFAs explode exponentially ($|B_0|=4 \to |B_1|=28 \to |B_2|=397 \to |B_3|=5{,}735 \to |B_4|=43{,}923$) with giant live SCCs (`[1] -> [20, 5] -> [209, ...] -> [2203, ...] -> [10107, ...]`) and sustained high topological entropy ($\lambda_{\max}(B_0)=10.0 \to \lambda_{\max}(B_1)=12.406 \to \lambda_{\max}(B_2)=12.331 \to \lambda_{\max}(B_3)=12.299$). Comparing exact center-closed $B_k$ against outer-only relaxations shows **virtually identical state counts and entropy** ($k=1$: 28 vs 28, $\Delta\lambda = 0$; $k=2$: 397 vs 402, $\Delta\lambda = 0.00011$), proving the state explosion is intrinsically an interior carry-alignment phenomenon rather than an unclosed-center artifact. Moreover, **$B_1$ covers all 19/19 1-grams, $B_2$ covers all 361/361 2-grams, $B_3$ covers 6,858/6,859 3-grams (missing only `(18, 18, 18)`), and $B_4$ covers `(18, 18, 18)` as well** (`U_4` achieves 100% 3-gram saturation, and all 18 symbols `0..17` self-loop in $B_1 \cup \dots \cup B_4$).
5. **Exact Necessary Feature (`18`-Run Persistence) vs Anchor Supply:** By elementary carry propagation, no word in $B_k = T^{-k}(F)$ can contain `18^{2k+1}` (and `(18, 18, 18)` is sharp-excluded from $B_3$ yet present in $B_4$). However, across $x_0 \dots x_{5000}$ the actual 196 orbit reaches max `18`-run length only `6` (at $t = 2735$) and 227 rows have zero `18`s, showing 196 cannot supply this uniform barrier.

---

## 2. Proof Status Ledger (Strict Epistemic Separation)

| Claim / Result | Status | Independent Verification / Evidence |
|---|---|---|
| Exact 46-state folded-word transducer $T$ (872 interior edges, 251 center edges) is unambiguous and computes $\operatorname{enc}(T(n))$ on all legal words $\mathcal{W}$ | **Paper proof + Finite computation** *(replicates `P196.Agent107FoldedTransducer`)* | 10-line induction (§3.1); verified exact + unique on $1 \le n \le 50{,}000$, 46 edge cases, and 196 orbit $x_0 \dots x_{2611}$ ([transducer_verification.json](evidence/transducer_verification.json)) |
| All-width laws: $T(\text{Special}) \subseteq F$, $T(\mathcal{W}) \subseteq \mathcal{W}$, $T(M_r) \subseteq M_{2r \bmod 9}$, $T(D_{11}) \subseteq D_{11}$ | **Exact all-width automaton proof** *(Python BFS over complete DFAs; `T(Special) ⊆ F` independently replicates `OneCarry.lean`)* | Product reachability: 92, 45, 485 reachable states ([transducer_verification.json](evidence/transducer_verification.json)) |
| No $K \le 2$ interior-state DFA separates $\{x_{1999}\}$ from $F \cup \{10E, \dots, 18E\}$ (rules out **all** Block-$k$, $k \ge 1$, and **all** Period-$P$, $P \ge 1$) | **Paper proof + Finite arithmetic check** *(zero solver trust)* | 6-line hand proof (§4.1); $p_{416}(x_{1999}) = 7$ and 9 width-2 depths checked ([final_checks.json](evidence/final_checks.json), [ice_dfa_synthesis.json](evidence/ice_dfa_synthesis.json)) |
| No $K \le 3$ interior-state DFA separates $\{x_5, x_{23}\}$ from $F \cup \{O10, 3\,O10, 9\,O10\}$ | **Paper proof + Finite arithmetic check** *(zero solver trust)* | 5-line hand proof (§4.2); 3 negative depths checked ([final_checks.json](evidence/final_checks.json)) |
| No nonempty closed safe $L \subseteq \mathcal{W} \setminus F$ exists in $\mathcal{D}_K$ for $K \le 2$ (for **any** decimal seed, all widths) | **Exact all-width MILP proof** *(HiGHS infeasibility, no symmetry breaking)* | $K=1$ (0.34s), $K=2$ (8.76s, 462 vars / 16,058 cons); positive control passes ([ice_dfa_synthesis.json](evidence/ice_dfa_synthesis.json)) |
| No $K \le 4$ ($P=1$) or $K \le 3$ (Mod-6) DFA separates $x_0 \dots x_{41}$ from $\mathrm{Pre}^*(F)$; no $K \le 2$ (Mod-6) DFA separates $x_{1999} \dots x_{2004}$ from $\mathrm{Pre}^*(F)$ | **Exact MILP MUS proof** *(all re-verified without symmetry breaking)* | Explicit finite MUS cores saved in [ice_dfa_synthesis.json](evidence/ice_dfa_synthesis.json) |
| Solver-free Myhill–Nerode lower bounds anchored at $x_0$: $P=1 \implies K \ge 33$; Mod-6 $\implies \sum K_r \ge 72$ ($\min K_r \ge 11$); Block-$2/3/4/6/12 \implies K \ge 22, 17, 16, 12, 9$ | **Paper proof (Myhill–Nerode) + Exact finite witness verification** *(zero solver trust)* | Every clique pair independently re-verified to exact palindrome ([deep_obstructions.json](evidence/deep_obstructions.json)) |
| Commutative / Multiset / Parikh No-Go at $x_{1999}$: 25/27 rows in $x_{1999} \dots x_{2025}$ (incl. $x_{1999}$ matching $\bmod 99$, and $x_{2006}$ preserving 4 outer pairs) permute into $B_1 = T^{-1}(F)$ | **Constructive counterexample proof** *(exact 834-digit integer witness)* | Concrete `witness_int_str` verified `encode_int` match, `mod 99 = 77`, step-1 in $F$, step-2 palindrome ([permutation_nogo.json](evidence/permutation_nogo.json)) |
| Exact preimage DFA sizes $\|B_0..B_4\| = 4, 28, 397, 5735, 43923$, $\|R_1\| = 450$, $\lambda_{\max}(B_0..B_3)$, outer-vs-center comparison, 3-gram coverage (`6858/6859` in $B_3$, `6859/6859` in $U_4$) | **Exact all-width automaton computation** *(subset construction + Hopcroft minimization)* | Cross-checked $B_1$ on $1..20{,}000$; `(18,18,18)` witness in $B_4$ verified to exact depth 4 ([preimage_hierarchy.json](evidence/preimage_hierarchy.json), [structural_analysis.json](evidence/structural_analysis.json), [final_checks.json](evidence/final_checks.json)) |
| `18`-Run Persistence: no word in $B_k$ contains `18^{2k+1}`; `(18,18,18)` absent from $B_3$ | **Paper proof** + **Exact DFA check** | 10-line induction (§5.3); exact DFA check confirms `(18,18,18)` is the unique missing 3-gram of $B_3$ |
| Step-2609 reordered control `z_2609` lies in $R_1$, avoids $B_0..B_4$, has 0 hits to $F$ in 50 steps, retains 350 carries at `G = -122` | **Finite computation** | Replayed directly from `research/permutation_2609.json` ([preimage_hierarchy.json](evidence/preimage_hierarchy.json)) |
| Existence/nonexistence of *any* regular closed safe invariant of arbitrary finite size $K \ge 5$ (or $K \ge 3$ at $x_{1999}$ alone), and persistence of 196 | **Unresolved / Open** | No Lean 4 formalizations were added (`lean/` empty, as no all-time proof candidate emerged) |

*Note on Lean 4:* No files under `formal/Continuum/*`, `pm_state.json`, daily queue, or site were modified. Because no all-time proof candidate emerged, no new Lean files were produced; all claims above are explicitly labeled by their true verification tier.

---

## 3. Exact Folded-Word Transducer & Verification (Section 1)

### 3.1 Encoding, Transducer, and Unambiguity Proof
Let $n \ge 1$ have decimal width $W \ge 1$ and units-first digits $d_0, \dots, d_{W-1}$ ($d_{W-1} \ge 1$), with mirror sums $p_i = d_i + d_{W-1-i} \in \{0..18\}$. We encode $n$ outside-to-center over the 30-symbol alphabet $\Sigma = \{P(0), \dots, P(18), E, O(0), O(2), \dots, O(18)\}$:
- Even width $W = 2m$ ($m \ge 1$): $[P(p_0), \dots, P(p_{m-1}), E]$ with $p_0 \ge 1$.
- Odd width $W = 2m + 1$ ($m \ge 0$): $[P(p_0), \dots, P(p_{m-1}), O(p_m)]$ with $p_0 \ge 1$ (and $p_0 \in \{2,4,\dots,18\}$ at $W = 1$).

The legal language $\mathcal{W}$ has a 4-state minimal complete DFA; the carry-free language $F$ (all sums $\le 9$) and Case II overflow-palindrome language `Special` (all sums $\in \{0, 11\}$) each have 4-state minimal complete DFAs.

The exact transducer $T$ ([folded_automata.py](experiments/folded_automata.py)) has **46 states**: `START`, 4 non-growth states `NG(a, b)` for $(a, b) \in \{0, 1\}^2$, 40 growth states `GR(a, b, s)` for $(a, b) \in \{0, 1\}^2, s \in \{0..9\}$, and `ACCEPT`. It has **872 interior pair-to-pair edges** (strictly letter-to-letter: 1 pair in $\to$ 1 pair out) and **251 terminating center edges** (emitting 1 symbol for $g=0$ or even-to-odd $g=1$, and 2 symbols `(P(y_m + s), E)` for odd-to-even $g=1$).

- **Prior-art calibration:** This matches the exact graph size of `P196.Agent107FoldedTransducer` (46 states, 872 edges, 251 terminating rows) documented in `taco-jpg/p196-algorithm` (commit `8973771e`). We make no novelty claim for the 1-step transducer itself.
- **Unambiguity & Exactness Proof (Paper Proof):** Let $w = \operatorname{enc}(p) \in \mathcal{W}$ have width $W$ and true addition carries $c_0 = 0, c_{j+1} = \lfloor (p_j + c_j)/10 \rfloor$ ($0 \le j < W$) with growth $g = c_W$ and emitted digits $y_j = (p_j + c_j) \bmod 10$ ($y_W = 1$ if $g=1$). In any accepting run of $T$ on $w$ with states carrying low-incoming $a_i$ and high-outgoing $b_i$ (and pending high digit $s_i$ if $g'=1$):
  1. Forward induction from $a_0 = 0$ via $a_{i+1} = \lfloor (p_i + a_i)/10 \rfloor$ forces $a_i = c_i$ for all $0 \le i \le m$.
  2. At the center, even $W=2m$ forces $b_m = a_m = c_m$, and odd $W=2m+1$ forces $b_m = \lfloor (p_m + a_m)/10 \rfloor = c_{m+1}$.
  3. Backward induction from $i = m-1$ down to $0$ using $b_{i+1} = e_i$ and $b_i = \lfloor (p_i + e_i)/10 \rfloor = \lfloor (p_{W-1-i} + c_{W-1-i})/10 \rfloor = c_{W-i}$ forces $e_i = c_{W-1-i}$ for every $i$ and $g' = b_0 = c_W = g$.
  4. When $g = 1$, forward induction from $s_0 = 1 = y_W$ via $s_{i+1} = (p_i + e_i) \bmod 10 = y_{W-1-i}$ forces $s_i = y_{W-i}$ for all $i$.
  Hence the true carry run is the **unique** accepting path on every $w \in \mathcal{W}$, and its output is identically $\operatorname{enc}(T(n))$.
- **Exhaustive Empirical Verification ([test_transducer.py](experiments/test_transducer.py)):** Verified unique accepting path and exact agreement with `n + int(str(n)[::-1])` on all $n \in \{1, \dots, 50{,}000\}$, 46 stress edge cases (widths 1–2, trailing zeros, long 9-runs, `Special` rows, depth-13 Case II seed `1587699791700303500000`), and the entire 196 orbit $x_0 \dots x_{2611}$ (up to width 1,099). Exact all-width product reachability verified $T(\text{Special}) \subseteq F$ (92 product states), $T(\mathcal{W}) \subseteq \mathcal{W}$ (45 states), $T(M_r) \subseteq M_{2r \bmod 9}$ (all $r \in 0..8$), and $T(D_{11}) \subseteq D_{11}$ (14-state DFA, 485 product states, where $D_{11}$ enforces $11 \mid n$ at odd width while leaving even width unrestricted since folded words do not fix $n \bmod 11$ at even width).

---

## 4. Exact Preimage Hierarchy, Synthesis Attempts & Bounded-State No-Go Theorems (Section 2)

### 4.1 Exact Preimages $B_k = T^{-k}(F)$ and Forward Reachability $R_d = T^d(\mathcal{W})$

From [preimage_hierarchy.py](experiments/preimage_hierarchy.py), [structural_analysis.py](experiments/structural_analysis.py), and [final_checks.py](experiments/final_checks.py):

| Layer | Minimal DFA States | Cumulative $\|U_k\|$ | New $\|B_k \setminus U_{k-1}\|$ | Top Live SCC Sizes | Spectral Radius $\lambda_{\max}$ ($H/\log 19$) | 1g / 2g / 3g Factor Coverage | Self-Loop Symbols in Live Core | Shortest New Word (Int) |
|---|---:|---:|---:|---|---:|---|---|---|
| $B_0 = F$ | 4 | 4 | 4 | `[1]` | `10.0000` (`0.7820`) | `10/19`, `100/361`, `1000/6859` | `0..9` | `O2` (`1`) |
| $B_1 = T^{-1}F$ | 28 | 31 | 29 | `[20, 5]` | `12.4059` (`0.8552`) | **`19/19`**, `209/361`, `2715/6859` | `0..4, 9..13` | `O10` (`5`) |
| $B_2 = T^{-2}F$ | 397 | 500 | 439 | `[209, 81, 75, 28]` | `12.3312` (`0.8532`) | `19/19`, **`361/361`**, `5519/6859` | `0..2, 5, 6, 9..11, 14, 15` | `1 O16` (`180`) |
| $B_3 = T^{-3}F$ | 5,735 | 7,656 | 6,426 | `[2203, 938, 777, 644, 386]` | `12.2987` (`0.8523`) | `19/19`, `361/361`, **`6858/6859`** | `0, 1, 3, 5, 7, 9, 10, 12, 14, 16` | `2 O16` (`280`) |
| $B_4 = T^{-4}F$ | 43,923 | *(>8k skip)* | *(>8k skip)* | `[10107, 7961, 4633, 3870, 3032]` | *(not run)* | **`(18,18,18)` present!** $\implies U_4$ has **`6859/6859`** | `0, 5..9, 14..17` | `O2` in $B_4$ |
| $R_1 = T(\mathcal{W})$ | 450 | — | — | — | `18.7814` (`0.9961`) | `19/19`, `361/361`, `6859/6859` | `0..18` | `O4` in $R_1 \cap F$ (`4`) |

- **Carry-containing infinite escape families in $B_k \setminus U_{k-1}$:**
  - $B_1 \setminus F$: `10 (10)^r E` (all sums $= 10$, reaches $F$ in 1 step for all $r \ge 0$).
  - $B_2 \setminus U_1$: `10 (10)^r O18` (reaches $F$ in 2 steps for all $r \ge 0$).
  - $B_3 \setminus U_2$: `5 8 (15 3)^r O12` (reaches $F$ in 3 steps for all $r \ge 0$).
  - Constant-depth uniform carry-loop families: `14^m E` (depth 3, $m \ge 1$), `15^m E` (depth 4, $m \ge 2$), `1 15^m O0` (depth 2, $m \ge 1$), `16^m E` (depth 3, $m \ge 2$), `1 17^m O0` (depth 4, $m \ge 2$), `1 9^m O18` (depth 6, $m \ge 1$).
- **Exact $B_4$ witness for `(18, 18, 18)` (unique missing 3-gram of $B_3$):**
  `18 1 2 0 2 1 9 4 5 9 0 13 18 18 18 O4` (integer `9120219459099992999400000000009`), verified to reach $F$ in **exactly 4 steps**.
- **Closure failures of structured single, Mod-6, and Block-$k$ languages:**
  - Single DFAs: `W \ U_0` (5 st) fails at `O10 -> 1 E`; `(W \ U_0) ∩ R_1 ∩ D_11` (914 st) fails at `10 E -> 1 O2`; `W \ U_1` (32 st) fails at `1 O16 -> 3 O12`; `W \ U_2` (501 st) fails at `2 O16 -> 5 O12`.
  - Mod-6 periodic families (`M_{196·2^r mod 9} ∩ D_11` intersected with `W\F`, `W\U_1`, `(W\U_1) ∩ R_1`, `W\U_2`; sizes **201**, **2,874**, **68,096**, and **49,207** states per phase): **every single phase fails closure** (shortest phase-0 witnesses: `2 14 E -> 5 9 E`, `1 15 E -> 3 11 E`, `5 11 E -> 11 3 E`, `18 O14 -> 9 14 E`).
  - Block-$k$ closure: Block-2 on `W \ U_1` (32 st) fails at `1 O16 --T^2--> 7 O4` ($\in U_1$); Block-3 on `W \ U_2` (501 st) fails at `2 O16 --T^3--> 2 6 E` ($\in F$).
- **Step-2609 reordered control diagnostic (`z_2609` from `research/permutation_2609.json`):**
  - `z_2609` belongs to $R_1$ (and $R_2$ as a folded row per `ancestry_strip.py`, not $R_3$), avoids all $B_0 \dots B_4$, and has **0 hits to $F$ in 50 forward steps**.
  - At offset 2 where Fourier energy turns negative (`G = -122`, width 1,099), `z_2609` still has **350 columns with $p_i \ge 10$** (`max p = 15`), and rebounds to `G = +51,836` (`588` carries) on offset 3 — confirming that negative $G$ alone is far from $F$.

### 4.2 Exact Bounded-State No-Go Theorems & Elementary Hand Proofs

**Recognizer class $\mathcal{D}_K$:** Complete deterministic DFAs over $\Sigma$ with $K$ interior states $\{0, \dots, K-1\}$ (start state $0$, transition table $\delta : \{0..K-1\} \times \{0..18\} \to \{0..K-1\}$, center-acceptance bits $\alpha : \{0..K-1\} \times \{E, O(0), \dots, O(18)\} \to \{0, 1\}$, intersected with $\mathcal{W}$, i.e., $K + 2$ total states including `ACCEPT`/`DEAD` sinks; note state `0` is unrestricted on re-entry). Every minimal complete DFA of $N$ states recognizing a nonempty $L \subseteq \mathcal{W}$ lies in $\mathcal{D}_{N-1}$ (and $\mathcal{D}_{N-2}$ if `DEAD` is distinct).

**Universal Block-$k$ & Period-$P$ Inheritance Lemma (Paper Proof):**
Suppose $(L, k)$ is *any* valid Block-$k$ certificate ($k \ge 1$: $x_a \in L$, $L \cap U_{k-1} = \emptyset$, $T^k(L) \subseteq L$) or $\{L_0, \dots, L_{P-1}\}$ is *any* valid Period-$P$ family ($P \ge 1$: $x_a \in L_{a \bmod P}$, $L_r \cap F = \emptyset$, $T(L_r) \subseteq L_{(r+1)\bmod P}$). For any $w \in \mathrm{Pre}^*(F)$ with $T^d(w) \in F$:
- In the Block-$k$ case, write $d = qk + r$ ($0 \le r < k$); then $T^{qk}(w) \in B_r \subseteq U_{k-1} \implies T^{qk}(w) \notin L \implies w \notin L$.
- In the Period-$P$ case, $w \in L_r \implies T^d(w) \in L_{(r+d)\bmod P} \cap F = \emptyset$, contradiction; hence $w \notin L_r$ for every $r$.
Therefore **any pure-separation UNSAT proof (using zero implication constraints) on $\{x_a\}$ vs $F \cup N^-$ ($N^- \subset \mathrm{Pre}^*(F)$) simultaneously rules out every Block-$k$ ($k \ge 1$) and every Period-$P$ ($P \ge 1$) invariant whose $x_a$-phase DFA lies in $\mathcal{D}_K$.**

#### Theorem A (6-Line Elementary Proof: No $K \le 2$ DFA at $x_{1999}$ for ANY Block-$k$ or Period-$P$)
*Status: Paper proof + finite arithmetic check (zero solver trust).*\
Let $D \in \mathcal{D}_2$ (states $\{0, 1\}$, start $0$) accept $w(x_{1999})$ and reject $F \cup \{10E, 11E, \dots, 18E\}$. (Every $pE$ for $10 \le p \le 18$ hits $F$ in $\le 23$ steps: `91..99` reach $F$ in `1, 1, 1, 1, 3, 3, 5, 23, 5` steps respectively.)
1. Since $w(x_{1999})$ has even width 834, it ends in `E`, so some $q_{\text{acc}} \in \{0, 1\}$ has $\alpha(q_{\text{acc}}, E) = 1$.
2. Because $L \cap F = \emptyset$, no state reachable from $0$ via $\{1..9\}\{0..9\}^*$ can accept `E`. Hence $K = 2$, $\delta(0, p) = q_{\text{bad}}$ (the unique state $\ne q_{\text{acc}}$) for all $p \in \{1..9\}$, and $\delta(q_{\text{bad}}, p) = q_{\text{bad}}$ for all $p \in \{0..9\}$.
3. **Case 1 ($q_{\text{acc}} = 1, q_{\text{bad}} = 0$):** To reach $1$ from $0$ on $w(x_{1999})$, some $p \in \{1..18\}$ must satisfy $\delta(0, p) = 1$. Since $\delta(0, 1..9) = 0$, necessarily $p \in \{10..18\}$. Then the legal word $[p, E]$ transitions $0 \xrightarrow{p} 1$ and is accepted since $\alpha(1, E) = 1$, contradicting $[p, E] \notin L$.
4. **Case 2 ($q_{\text{acc}} = 0, q_{\text{bad}} = 1$):** Here $\delta(0, p) = 1$ for all $p \in \{1..9\}$ and $\delta(1, p) = 1$ for all $p \in \{0..9\}$. Therefore **every** state in $\{0, 1\}$ maps to $1 = q_{\text{bad}}$ upon reading any symbol in $\{1..9\}$. Directly checking $w(x_{1999})$ shows its final interior mirror sum before `E` is $p_{416}(x_{1999}) = 7 \in \{1..9\}$ (tail `... 16 4 9 7 E`). Thus $w(x_{1999})$ must land in $q_{\text{bad}} = 1$ immediately before `E` and cannot be accepted. Contradiction. $\square$

#### Theorem B (5-Line Elementary Proof: No $K \le 3$ DFA Separates $\{x_5, x_{23}\}$ from $F \cup \{O10, 3\,O10, 9\,O10\}$)
*Status: Paper proof + finite arithmetic check (zero solver trust).*\
On the 196 orbit, $w(x_5) = \text{`9 3 O10`}$ and $w(x_{23}) = \text{`17 9 9 10 9 8 E`}$, while `O10` (`5`), `3 O10` (`350`), and `9 O10` (`950`) hit $F$ in 1, 1, and 2 steps. Suppose $D \in \mathcal{D}_3$ accepts $w(x_5), w(x_{23})$ and rejects $F \cup \{O10, 3\,O10, 9\,O10\}$.
1. Let $q_1 = \delta(0, 9)$, $q_2 = \delta(q_1, 3)$, and $q_3 = \delta(0, 3)$. Since $w(x_5) \in L$, $\alpha(q_2, O10) = 1$, whereas `O10`, `9 O10`, `3 O10` $\notin L$ force $\alpha(q, O10) = 0$ for $q \in \{0, q_1, q_3\}$. Hence $q_2 \notin \{0, q_1, q_3\}$.
2. If $q_1 = 0$, then $q_2 = \delta(0, 3) = q_3$, contradiction. Therefore $0, q_1, q_2$ are all **three distinct states** of $D$.
3. Both $q_1 = \delta(0, 9)$ and $q_2 = \delta^*(0, 9\,3)$ are $F$-reachable, so $\alpha(q_1, E) = \alpha(q_2, E) = 0$. Since $w(x_{23}) \in L$ ends in `E`, the unique remaining state `0` must satisfy $\alpha(0, E) = 1$ and cannot be $F$-reachable.
4. Hence $\delta(0, p) \in \{q_1, q_2\}$ for all $p \in \{1..9\}$ and $\delta(q_1, p), \delta(q_2, p) \in \{q_1, q_2\}$ for all $p \in \{0..9\}$. Reading the final interior symbol `8` of $w(x_{23}) = \text{`17 9 9 10 9 8 E`}$ therefore maps every state into $\{q_1, q_2\}$, neither of which accepts `E`. Contradiction. $\square$

#### Summary Table of All Synthesis & Bounded-State No-Go Results

| Method & Target Class | State Budget | Verdict | Verified Proof / Witness |
|---|---|---|---|
| Direct All-Width MILP (ANY nonempty $L \subseteq \mathcal{W} \setminus F$, **all seeds**) | $K = 1, 2$ | **INFEASIBLE** | Exact HiGHS proof without sym-breaking (`0.34s`, `8.76s`; $K=3$ timed out at 180s) |
| ICE-CEGAR, $P = 1$, anchored at $x_0 \dots x_{24}$ | $K = 2, 3, 4$ | **UNSAT** | MUS verified no-sym (`K=2`: 2p+1n; `K=3`: 2p+3n; `K=4`: 25p+28n; $K=5$ timed out at 59s) |
| ICE-CEGAR, $P = 1$, anchored at **$x_{1999}$** | $K = 2$ | **UNSAT** | MUS: 1p (`x_1999`) + 9n (`10E..18E`), verified no-sym (+ 6-line hand proof; $K=3, 4$ hit length-3 counting timeout) |
| ICE-CEGAR, **Mod-6** ($P = 6$), anchored at $x_0 \dots x_{41}$ | $K = 2, 3$ / phase | **UNSAT** | MUS verified no-sym (phase 5 alone: 2p+1n for $K=2$, 2p+3n for $K=3$) |
| ICE-CEGAR, **Mod-6** ($P = 6$), anchored at **$x_{1999} \dots x_{2004}$** | $K = 2$ / phase | **UNSAT** | MUS verified no-sym ([ice_dfa_synthesis.json](evidence/ice_dfa_synthesis.json)) |
| **Myhill–Nerode Clique (Solver-Free)**, $P = 1$ ($x_0 \dots x_{179}$) | **$K \ge 33$** | **LOWER BOUND** | 33-clique, **528/528** pairs verified to exact palindromes ([deep_obstructions.json](evidence/deep_obstructions.json)) |
| **Myhill–Nerode Clique (Solver-Free)**, **Mod-6** ($x_0 \dots x_{239}$) | **$\sum K_r \ge 72$** | **LOWER BOUND** | Per-phase cliques: `12, 13, 11, 12, 12, 12` (397 verified pairs) |
| **Myhill–Nerode Clique (Solver-Free)**, **Block-$k$** ($x_0 \dots x_{299}$) | **$K \ge 22, 17, 16, 12, 9$** | **LOWER BOUND** | Exact cliques for $k = 2, 3, 4, 6, 12$ respectively |

---

## 5. Decisive Structural Obstructions (Section 3)

### 5.1 Exact Multiset-Permutation No-Go at $x_{1999}$ (Eulerian-Flow MILP)
In [permutation_and_block_attacks.py](experiments/permutation_and_block_attacks.py), we encoded "does an interior mirror-sum permutation of $w(x_t)$ lie in $B_1 = T^{-1}(F)$?" as an exact connected Eulerian-trail MILP over the 28-state graph of $B_1$ with lazy subtour elimination and Hierholzer trail extraction.
- **Result across $x_{1999} \dots x_{2025}$:** **25 of 27** actual 834–845-digit 196 rows have an exact interior permutation in $B_1$ (only $t = 2013$ and $t = 2016$ are proved infeasible in $B_1$ in 0.04s / 0.15s).
- **Explicit $x_{1999}$ Counterexample Witness ([permutation_nogo.json](evidence/permutation_nogo.json)):** Reordering the 417 mirror pairs of $x_{1999}$ into a growth-shifted dipole lattice (`18 0 18 0 ... 8 10 8 10 ... 14 4 14 4 ... 17 9 17 9 ... 16 2 16 2 ...`) and adjusting even-width digit splits to match $x_{1999} \equiv 77 \pmod{99}$ yields a concrete 834-digit integer $\tilde{x}_{1999}$ sharing $x_{1999}$'s exact width, center marker `E`, mirror-sum multiset, all symmetric moments ($S, Q, G$), and residue $\bmod 99$, such that $T(\tilde{x}_{1999}) \in F$ (0 carries across all 835 columns) and $T^2(\tilde{x}_{1999})$ is an exact 835-digit palindrome (`99999999999988998999...`). At $t = 2006$, the permutation simultaneously preserves the **first 4 outer mirror pairs**.
- **Consequence:** No language invariant under permuting interior mirror sums — regular or arbitrary — can ever prove one-carry persistence from $x_{1999}$.

### 5.2 Outer-Only vs Simultaneous Center-Closed Reachability
Comparing exact center-closed $B_k$ against `outer_only_preimage_dfa` (which drops all center-closing carry equations):
- $k = 1$: exact 28 states ($\lambda_{\max} = 12.405946$) vs outer-only 28 states ($\lambda_{\max} = 12.405946$); center closing kills spurious short words starting at `O6`.
- $k = 2$: exact 397 states ($\lambda_{\max} = 12.331206$) vs nested outer-only 402 states ($\lambda_{\max} = 12.331319$); center closing kills spurious words starting at `O4`.
- **Diagnostic conclusion:** Center equations impose only a boundary condition ($O(1)$ state overhead, $\Delta\lambda < 0.0002$). The $\sim 14\times$ per-layer state blowup and $\lambda_{\max} \approx 12.3$ entropy come from **shared interior carry-alignment choices across columns**, where growth ($g=1$) shifts the pairing between low and high emitted digits.

### 5.3 Necessary Feature of $B_k$ (`18`-Run Persistence) vs Actual Anchor Supply
**Theorem (`18`-Run Persistence, Paper Proof):** If a folded word $w$ contains $L \ge 3$ consecutive mirror sums `18` at indices $a \dots b$, then at every $i \in [a+1, b-1]$ both $c_i = 1$ (forced by $p_{i-1} = 18$) and $c_{W-1-i} = 1$ (forced by $p_{i+1} = 18$), so column $i$ emits $y_i = y_{W-1-i} = 9$.
- If $g = 0$: $p'_i = 9 + 9 = 18$ on $[a+1, b-1]$ (length $\ge L - 2$).
- If $g = 1$: $p'_i = y_i + y_{W-1-(i-1)} = 9 + 9 = 18$ on $[a+1, b]$ (length $\ge L - 1$, since $p_{a+1}=18$ also forces $y_{W-1-a}=9$ and $p_{b-1}=18$ forces $y_b=9$).
Hence by induction **no word in $B_k = T^{-k}(F)$ can contain `18^{2k+1}`**. Moreover, `(18, 18, 18)` forces at least `[>=17, 18, >=17]` (if $g=0$) or `[18, 18]` (if $g=1$) at step 1 and retains a sum $\ge 12$ at step 3, explaining why `(18, 18, 18)` is the **unique** missing 3-gram of $B_3$ (`6858/6859`), while our explicit $B_4$ witness shows the bound is sharp at $k = 4$.

**Anchor supply test ($t = 0..5000$):** Across the actual 196 orbit through $t = 5000$, the maximum contiguous `18`-run has length only **6** (at $t = 2735$; distribution `{0: 227, 1: 1686, 2: 2411, 3: 561, 4: 100, 5: 14, 6: 2}`). Thus the 196 orbit does not maintain long `18`-runs. Meanwhile, at the tail anchor $x_{1999} \dots x_{2119}$, **71.1%** (`4,550 / 6,400`) of short-prefix $\times$ short-suffix splices hit $F$ within 30 steps — showing that any regular invariant accepting the tail must strictly segregate outer-prefix states from near-center states.

---

## 6. Exact Rerun Commands & Resource Limits

All scripts use Python 3 (`numpy`, `scipy` / HiGHS for MILP; pure Python stdlib for transducer and DFA operations; verified on Python 3.14.3, Windows PowerShell 5.1). Run from the run folder `.\research\agent_results\2026-12-15_1752_one-carry`:

```powershell
# 1. Exact 46-state transducer verification (1..50,000 + 46 edge cases + 196 orbit t=0..2611 + all-width laws; ~9s CPU):
python -u experiments\test_transducer.py

# 2. Exact preimage hierarchy B_0..B_4, forward image R_1, step-2609 diagnostic, closure probes (~171s CPU; 150k subset cap, 90s/layer):
python -u experiments\preimage_hierarchy.py

# 3. Entropy lambda_max, 1/2/3-gram coverage, outer-only vs center-closed comparison, Mod-6 structured families (~675s CPU):
python -u experiments\structural_analysis.py

# 4. Direct all-width MILP (K=1,2 all seeds) + ICE-CEGAR & Mod-6 UNSAT/MUS prover (~477s CPU; 90-100s/budget, 25s MUS cap):
python -u experiments\ice_dfa_learner.py

# 5. Tail-anchor x_1999 targeted K=2,3 pure-separation & CEGAR checks (~240s CPU):
python -u experiments\anchor1999_k3_and_b4.py

# 6. Exact Eulerian-flow MILP permutation attack on x_1999..x_2025 into B_1/B_2 (~69s CPU; 15s/row cap):
python -u experiments\permutation_and_block_attacks.py

# 7. Solver-free Myhill-Nerode cliques (P=1, Mod-6, Block-k), missing B_3 3-gram, depth families (~184s CPU):
python -u experiments\deep_obstructions.py

# 8. Block-2/3 checks, B_4 self-loops & (18,18,18) witness, 18-run census (t=0..5000), hand-proof verification (~66s CPU):
python -u experiments\final_checks.py
```

**Resource limits hit during exploration (recorded transparently):**
- $R_2 = T^2(\mathcal{W})$ exceeded the 150,000-subset determinization cap.
- $U_4 = U_3 \cup B_4$ product (`7656 × 43923`) was skipped above the 8,000-state product threshold (`B_4 = 43,923` itself was computed exactly).
- Direct all-width all-seed MILP at $K = 3$ (1,173 vars / 77,469 cons) timed out at 180s.
- ICE-CEGAR hit timeout at $K = 5$ ($P=1$, $x_0$, 59s), $K = 3, 4$ ($P=1$, $x_{1999}$, 90–120s due to length-counting escape into length-3+ negatives).
- Eulerian-flow MILP into $B_2$ (397 states) on the two $B_1$-infeasible rows $x_{2013}, x_{2016}$ hit the 5-subtour-round cap.

---

## 7. Smallest Remaining Gap & Recommended Next Target

1. **Meta-obstruction on $\mathrm{Pre}^*(F)$:** Because $\mathrm{Pre}^*(F)$ is regular if and only if either no base-10 Lychrel number exists ($\mathrm{Pre}^*(F) = \mathcal{W}$) or there exists a nonempty closed safe regular language $L = \mathcal{W} \setminus \mathrm{Pre}^*(F)$, ruling out *all* regular invariants of *arbitrary* finite state count $K$ for 196 without settling 196 would require proving an unconditional structural property of the 196 orbit itself (e.g., that for every $K$, some $K$-state pumping/excision of $\{w(x_t) : t \ge 1999\}$ enters $\mathrm{Pre}^*(F)$ — a pumping-obstruction theorem on the actual orbit).
2. **Concrete smallest gap for bounded-state tail-anchor No-Go ($x_{1999}$):** Our 6-line hand proof closes $K \le 2$ at $x_{1999}$ for all Block-$k$ and Period-$P$, while $K = 3$ escaped pure width-$\le 3$ separation via length-counting (`len >= 3`). Pre-seeding `K = 3` at $x_{1999}$ with verified length-3+ negative words plus our exact 834-digit permutation witness $\tilde{x}_{1999} \in B_1$ (or running a dedicated SAT solver such as CaDiCaL/Kissat on the $K = 3$ direct all-width all-seed CNF) is the cleanest next step to close $K = 3$ unconditionally.
3. **Why whole-word regular invariants likely cannot prove 196 directly:** Every small-order local property (1/2/3-grams, unordered histograms/Parikh vectors, symmetric moments, residues mod 99, 1-step ancestry $R_1$, and outer-only carry runs) is already saturated by $U_4 = \bigcup_{k=0}^4 T^{-k}(F)$ ($\lambda_{\max} \approx 12.3$, 100% 3-gram coverage, 18/19 self-loops, 25/27 $x_{1999..2025}$ rows permutable into $B_1$), and any single DFA anchored at 196 must exceed 33 interior states ($\ge 72$ across Mod-6). Unless 196 enters a hidden sparse non-trivial regular attractor (for which zero evidence exists through $t = 100{,}000+$), a proof of 196 must exploit **non-regular quantitative/global correlation** (e.g., joint interior/exterior credit renewal as in `LYC-040–045`, or a non-finite-state invariant tracking unbounded carry balance across shifting growth alignments).
