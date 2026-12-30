# Sources, Revisions, and Prior-Art Comparison

Recorded on 2026-12-14 (São Paulo time, UTC-3) before claiming novelty for any result in this run.

## 1. Local Project (`palindrome-continuum`)

- **Checkout root:** `.`
- **Pinned Lean toolchain:** `leanprover/lean4:v4.34.0` (`formal/lean-toolchain`)
- **Certified local modules inspected:**
  - `formal/Continuum/Common.lean` — `digitsFuel`, `digits` (LSD-first), `IsPalindrome`
  - `formal/Continuum/ReverseAdd.lean` — `decimalReverse`, `reverseAdd`, `decimalOrbit`, `PositiveHit`, `decimal_hits_below_196` (LYC-001)
  - `formal/Continuum/Columns.lean` — `val`, `digit`, `pairs`, `addCols`, `decimal_mirror_add_correct` (LYC-002)
  - `formal/Continuum/CarryRun.lean` — `Run`, `Good`, `run`, `real_run`
  - `formal/Continuum/Criterion.lean` — `Free`, `Special`, `Sym`, `free_iff`, `overflow_necessity`, `special_pal`, `decimal_palindrome_criterion` (LYC-003)
  - `formal/Continuum/Window.lean` — `observation`, `history4`, `decimal_window_obstruction`, `no_window_rule` (LYC-004)
  - `formal/Continuum/Residues.lean` — `decimal_orbit_residues`, `fill_residue`, `decimal_window_limits` (LYC-004)
  - `formal/Continuum/Edges.lean` — `Edge`, `Edge.next`, `Edge.allows`, `boundary`, `pairAt`, `lift_column`, `decimal_backward_edge` (LYC-005)
  - `formal/Continuum/Projection.lean` — `view`, `scan`, `lo`, `hi`, `top`, `project`, `tag`, `options`, `project_law`
  - `formal/Continuum/Survival.lean` — `possible`, `Fits`, `survives`, `Excluded`, `exclude`
  - `formal/Continuum/PrefixFamily.lean` — `front`, `BadPrefix` (`11de` with `d > e + 1`), `double_step_prefix`, `orbit196_prefix_exclusion` (LYC-007)
  - `formal/Continuum/Witnesses.lean` — `path112`, `pathentry112`, `path138`..`path790`, `decimal_112_obstruction` (LYC-006), `decimal_family_obstruction` (LYC-007)
- **Audit finding on local proofs:** Line-by-line review of all twelve modules above found **no soundness bugs, proof holes, or encoding mismatches**. `lift_column` and `project_law` remain valid even at the overlap threshold $L = k + 1$, and `PrefixFamily.double_step_prefix` holds down to $L(y) = 4$ ($L(x) = 3$).
- **Scope boundary:** The daily researcher owns LYC-008 (the `1121` rank-certificate problem); this run deliberately avoids duplicating `1121` as a target.

## 2. External Primary Sources (Pinned Revisions & Hashes)

### 2.1 P196 Algorithm Repository (`taco-jpg/p196-algorithm`)

- **Repository URL:** `https://github.com/taco-jpg/p196-algorithm`
- **Pinned `main` commit:** `8973771e889a4de97d7e02fb1ef434a02c649ba4` (2026-11-30T02:53:16Z, *"NestedBand (F1-C): two-level format soundness, base-9 controls, Lean stationary p11/p12 9-wire no-go, and base-10 closures"*)
- **Local downloaded snapshots (`evidence/external/`):**
  - `RESULTS.md` (`P196_RESULTS.md`, 272,004 bytes, SHA-256 `31ffe7eb4d58b7c1...` — full hashes in `evidence/external/manifest.json`)
  - `OPEN_PROBLEMS.md` (`P196_OPEN_PROBLEMS.md`, 4,271 bytes)
  - `lean/P196/Agent117RemainingCycles/Cycle112_k8.lean` (39,913 bytes, SHA-256 `cb096a28462e250a125251e9e80b887c2f9573f12a6c6372c01c9b521477771f`, git blob `33d8cae45344a2a6babeb72fa6529b7800f2c964`)
  - `calculation/prefix4_status.csv` (379,356 bytes, 9,000 four-digit prefixes)
- **Key P196 theorems & hypothesis comparisons:**
  - `Agent117.Cycle112_k8.no_checked_tree_contains_p0` / `checkInitial_fails`: method-limit witness at $k = 8$ from `p0 = [1,1,2,9,9,5,4,1]` (2,980 backward entry edges, 8-edge cycle through `z = [1,5,10,11,5,9,12,4]`). Uses little-endian base-19 packed pair sums with forward carry bit in LSB.
  - `P196.PrefixCycleLift.Cycle398`: lifts only `Cycle398_k7` rows 31..28; local `Witnesses.lean` generalized this across all 14 `Agent117RemainingCycles`.
  - `P196.Agent124Prefix620.ancestry_620` & `Agent104.Prefix620Witness.exact_trajectory`: sharp ancestry bound $t \le 12$ for prefix `620`, attained by `19014942070 -> 62003033030026` at step 12 (first-hit includes $t = 0$ in P196; positive-time $t \ge 1$ in local convention; same witness).
  - `P196.Agent14CarryfreeSaturation` & `P196.Agent51OverflowSaturation`: residue saturation mod 99 for carry-free ($L \ge 5$ odd / $L \ge 2$ even) and overflow ($L \ge 18$) one-step palindromes, without matching arbitrary outer $k$-digit windows or arbitrary modulus $M$ or multi-step histories.
  - `P196.Sprint.Agent03.EnrichedNoGain` (`proj_iff`, `enriched_invariant_covers`): proves unguarded enrichment of the *forward* $k$-column prefix abstraction adds no new prefix exclusions; distinct from our Line 1 multi-step/arbitrary-modulus/closure window obstructions and global witness-block no-go results.
  - `P196.Agent107FoldedTransducer`: 46-state exact folded transducer for one reverse-and-add step.
  - `calculation/prefix4_status.csv` status breakdown (9,000 four-digit prefixes): `lean_main` = 5,808, `lean_offline` = 42, `search_only` = 13, `cycle` = 1,030, `nodecap` = 2,089, `leadone` = 18.
  - **Critical prior-art gap identified in `prefix4_status.csv`:** P196 marked all 18 prefixes with leading digit `1` and all digits $\le 2$ (`1100..1102`, `1110..1112`, `1120..1122`, `1200..1202`, `1210..1212`, `1220..1222`) as `leadone` ("method not applicable"). By Ando's Theorem 3.7 / `Criterion.lean`, overflow palindromes have digits $y_i = e_{i-1} + e_i$ with $e_0 = 1$, $e_i \in \{0, 1\}$, which allows **only 8** four-digit prefixes (`1100, 1101, 1111, 1112, 1210, 1211, 1221, 1222`). The remaining **10 `leadone` prefixes** (`1102, 1110, 1120, 1121, 1122, 1200, 1201, 1202, 1212, 1220`) can NEVER arise from overflow! (Local `PrefixFamily.lean` eliminated `1120`; daily researcher takes `1121`; the other 8 were completely unexploited.)

### 2.2 Ando (2026) — Carry Asymmetry Framework (`nkc-daiki/196-carry-asymmetry`)

- **Repository URL:** `https://github.com/nkc-daiki/196-carry-asymmetry`
- **Pinned `main` commit:** `756adc6f3bd939c8616326f43209f39d6b44decf` (2026-02-23T09:27:25Z, *"v3: complete palindrome characterization (Theorem 3.7)"*)
- **Local downloaded snapshot:** `evidence/external/Ando_paper.tex` (40,856 bytes)
- **Key theorems & hypotheses:**
  - Theorem 3.1 (`thm:carry-asym`) & Proposition 3.2 (`cor:not-pal-cL0`): carry asymmetry and non-palindromicity when $c_L = 0$ and $\exists j, p_j \ge b$.
  - Theorem 3.7 (`thm:complete-char`): for $b \ge 3$ and positive $L$-digit $n$, $n + \text{rev}(n)$ is a palindrome iff either (I) all $p_i < b$ ($c_L = 0$) or (II) all $p_i \in \{0, b+1\}$ ($c_L = 1$). Formalized for $b = 10$ in local `Criterion.lean`.
  - Theorem 4.4 (`thm:conditional`): conditional probabilistic bound assuming Condition W2 (digit non-degeneracy); not an unconditional deterministic proof.
  - Open Question 7.2 (`q:degeneracy`): asks whether one can directly rule out Case II (`Special`, all $p_i \in \{0, 11\}$) along 196 without W2.

### 2.3 Classical Literature & Benchmarks

- **OEIS A006960 / A023108 / A033665:** 196 orbit, Lychrel candidates, delayed-hit controls (`89` and `98` first hit `8813200023188` at step 24).
- **Sprague (1963) / Trigg (1973):** Binary non-convergence proofs ($10110_2 = 22_{10}$); relies on Case II being algebraically empty in base 2 ($b + 1 = 3 > 2(b - 1) = 2$).
- **Holte (1997) / Diaconis & Fulman (2009):** Carry Markov chain spectral gap $\lambda_2 = 1/b$ for random operands (does not govern deterministic single-seed orbits).
- **Rajasekaran, Shallit & Smith (STACS 2018); Chen, Hong, Lin & Rümmer (2017); Esparza, Raskin & Welzel-Mohr (CONCUR 2022):** Folded-word automata and regular model checking frameworks.
