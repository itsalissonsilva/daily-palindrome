# Handoff — Independent Investigation of the Decimal 196 Problem

**Date (São Paulo, UTC-3):** 2026-12-14 / 2026-12-15\
**Investigator:** Antigravity (independent exploratory session)\
**Run folder:** `research/agent_results/2026-12-14_2135_antigravity/`

---

## Executive Verdict: Was 196 Resolved?

**No — the decimal 196 problem remains unresolved.** Neither a palindrome hit on the 196 orbit nor an all-time non-convergence proof was obtained.

**Why it remains open (and what we proved instead):**
Our exhaustive exploration mapped the exact mathematical walls of all three approaches — refuting local/modular/multi-step window invariants, fixed-width interior block families ($w \le 3$), center-mirror backward trees, and naive scalar energy closure — while producing **two major original breakthroughs** that advance the state of the art beyond `taco-jpg/p196-algorithm` (commit `8973771e`) and Ando (2026, commit `756adc6f`):

1. **The Center-Collision Wave Theorem & Co-Reachability Automaton (Line 2 + Line 3, paper proof + finite computation):** A 6-line universal theorem proving that $(c_r = 1, c_{L-r} = 0, y_{L-r} = 9)$ is an absorbing dead trap for `Free` palindromes of *all* lengths $L$, generalized to a 2-step simultaneous automaton (477 dead states / 1,936; 0 soundness misses across 6,621 full-length exact tests). At widths $k \le 5$ alone, this mechanism **newly excludes 135 open four-digit prefixes** in P196's `prefix4_status.csv` — including **86 `nodecap`** (which hit P196's 30M-node cap at $k = 10$), **33 `cycle`** (spurious width-10 cycles), **8 `leadone`** (7 disjoint from LYC-008 `1121`), and **15 entire 3-digit cells** (`120, 131, 142, 153, 164, 175, 186, 275, 351, 362, 373, 483, 670, 681, 692`), notably closing **`164`** and **`275`** (two of the 13 famous width-7 cycle-obstructed 3-digit prefixes in P196 and local `Witnesses.lean`).
2. **Exact 2-Step Case II (`Special` / Overflow) SFT Rigidity & Depth-13 Construction (Line 3 $\to$ Line 2, paper proof + finite computation):** Proved that only 8 of P196's 18 `leadone` prefixes can arise from overflow, and that every 2-step predecessor $x$ of a `Special` palindrome satisfies an exact `101`-free palindromic carry SFT ($p_i(x) \in \{0, 5, 9, 10, 15\}$, $g = 0$). This kills **16 of 18 `leadone` prefixes in the Case II branch** — leaving only the zero-reservoir rays `1111000...` and `1210000...` — and simultaneously uncovered a concrete 22-digit seed (`1587699791700303500000`) whose **first** palindrome is a **depth-13 Case II overflow palindrome** (`12100000001211210000000121`), proving Case II also defeats low-rank prefix-only bounds.

> **Formalization status:** Per user direction (*"dont get stalled on lean proofs, your approach should be exhaustive exploratory, once you have a strong proof candidate you can ask me of formalization"*), Lean kernel verification of our drafted files in `lean/` was dropped before completion. **None of our new claims is labeled `Lean-checked`** — every new result below is explicitly labeled **paper proof**, **finite computation**, **refuted**, or **unresolved**. Only pre-existing `formal/Continuum/*` results are `Lean-checked`.

---

## Results Summary Across All Three Approaches

| Approach | Strongest New Result | Status | Detailed Report |
| --- | --- | --- | --- |
| **1. Inductive Invariants** | Universal closure-based obstruction & arbitrary-modulus filling ($\forall M$ coprime to 10); defeated `carry_count` + `digit_sum` 2-step enrichment at `t = 29`; broke 3-step (`t = 67`) and 6-step (`t = 156, d = 10`) window histories; stress-tested local `G = Q - 9S` & `EnergyTransfer` on $d = 261, 293$ delayed hits (157–169 consecutive $G > 0$ steps at $L = 131$ collapsing to palindrome in 2 steps). | **paper proof** / **finite computation** / **refuted** (local/modular/history classes); 196 **unresolved** | [`01-invariants.md`](01-invariants.md) |
| **2. Backward Reachability** | **Center-Collision Wave Theorem** (`(1,0,9)` 1-step trap + 477-state 2-step dead set) newly closes **135** open P196 four-digit prefixes at $k \le 5$ (86 `nodecap`, 33 `cycle`, 8 `leadone`, 6 `lean_offline`, 2 `search_only`) and **15 entire 3-digit cells** (incl. `120`, `164`, `275`); kills **16/18** `leadone` prefixes in Case II; closes `112995418`/`112995419` ($k = 9$); independently reconstructed `Cycle112_k8`; solved complete Center-Mirror Automaton at $k = 2, 3$ (excluding even `(11,0,0)` Special center); built concrete **depth-13** first-hit Case II seed `1587699791700303500000`. | **paper proof** / **finite computation**; `112995410..7`, `1123` ($k \ge 7$), and 196 **unresolved** | [`02-backward.md`](02-backward.md) |
| **3. Carry Dynamics** | Proved 8-prefix overflow classification, exact 2-step `Special` `101`-free symmetric carry SFT, exact contiguous block transition law, unconditional 2-step witnesses (`148/361` at $w=2$ incl. $W \times W$; `4,134/6,859` at $w=3$) & 3-step witnesses (`1,287/6,859`), and **Exact Parity-Carry Identity** ($g=0 \implies p'_i$ odd $\iff c_i \ne c_{L-1-i}$, explaining 196's $\operatorname{Var}[p] = 23.55$, $\chi^2 = 42{,}049$); proved width-2 (361/361 via 138 seeds) & width-3 (6,859/6,859) **Interior No-Go Theorems** and healed 15-col interior blocks of 196. | **paper proof** / **finite computation** / **refuted** ($w \le 3$ closed interior motifs); 196 **unresolved** | [`03-carries.md`](03-carries.md) |

---

## Strongest Evidence & File Map

- **Primary sources & prior-art audit:** [`sources.md`](sources.md), [`evidence/external/manifest.json`](evidence/external/manifest.json)
- **Line 1 witnesses:** [`evidence/line1_witnesses.json`](evidence/line1_witnesses.json) (`t = 29` enriched, `t = 67` $m=3$, `t = 156` $m=6$)
- **Line 2 Center-Collision census (135 new 4-digit exclusions, 15 new 3-digit cells):** [`evidence/center_collision_results.json`](evidence/center_collision_results.json)
- **Line 2 `Cycle112_k8` independent reconstruction & `1123` / `11299541*` evidence:** [`evidence/indep_112_reconstruction.json`](evidence/indep_112_reconstruction.json), [`evidence/line2_rank_certificates.json`](evidence/line2_rank_certificates.json), [`evidence/line2_1123_and_k9_cycles.json`](evidence/line2_1123_and_k9_cycles.json), [`evidence/line2_cycles_and_lifting.json`](evidence/line2_cycles_and_lifting.json)
- **Line 3 compact width-2 No-Go cover (138 seeds):** [`evidence/w2_lean_cover.json`](evidence/w2_lean_cover.json), [`evidence/w2_nogo_cover.json`](evidence/w2_nogo_cover.json)
- **Unverified Lean 4 drafts (ready for formalization if selected):** [`lean/Line1WindowObstructions.lean`](lean/Line1WindowObstructions.lean), [`lean/Line2RankCertificates.lean`](lean/Line2RankCertificates.lean), [`lean/Line3CarryWitnesses.lean`](lean/Line3CarryWitnesses.lean), [`lean/Line3BlockNoGo.lean`](lean/Line3BlockNoGo.lean) *(not Lean-checked)*.

---

## Exact Reproduction Commands

All experiments use standard-library Python 3 (verified on Python 3.14.3, Windows PowerShell 5.1) from the run directory `.\research\agent_results\2026-12-14_2135_antigravity`:

```powershell
# 1. Center-Collision Wave Automaton soundness test (6,621 tests, 0 misses) + full 3,192-prefix P196 census (k<=5):
python -u experiments\center_collision_power_test.py

# 2. Case II (Special) SFT verification (1..200k), adaptive k=4..10 refinement, exact full-length census (L_z<=23), and depth-13 seed:
python -u experiments\explore_deep_frontiers.py
python -u experiments\kill_case2_special.py
python -u experiments\exact_full_length_special.py
python -u experiments\attack_special_ceiling.py

# 3. Center-Mirror Projection Automaton (k=2, k=3), 196 interior statistics (t=100..1499), and 3-step w=3 witness census:
python -u experiments\explore_center_and_global_frontier.py

# 4. Energy Persistence G=Q-9S stress-test on d=24, 55, 261, 293 delayed palindromes & potential comparison:
python -u experiments\explore_energy_and_unbounded_case2.py

# 5. Independent Cycle112_k8 reconstruction, Line 1 witnesses (t=29, 67, 156), and Line 3 width-2/3 No-Go covers:
python -u experiments\line2_indep_112.py
python -u experiments\line1_invariants_probe.py
python -u experiments\phase3_deep_dive.py
```

---

## Most Promising Next Experiments & Top Formalization Candidates

### Strongest Proof Candidates Ready for Lean 4 Formalization (Ranked)
1. **Center-Collision Wave Theorem + 135 New Prefix Exclusions (15 New 3-Digit Cells incl. `164`, `275`, `120`):** The 1-step `(1, 0, 9)` trap proof is ~25 lines of Lean (exact induction over `CarryRun.Run`), requires zero heavy kernel arithmetic for the 55 depth-0 prefixes, and immediately certifies 111+ prefixes that broke P196's 30M-node width-10 search. Adding the 2-step finite co-reachability check certifies all 135 prefixes and 15 full 3-digit cells (and cleanly avoids LYC-008 `1121` by omitting it if desired).
2. **Exact 2-Step Case II (`Special`) SFT + 16/18 `leadone` Case II Exclusions + Concrete Depth-13 Case II Witness:** Clean structural characterization (`101`-free symmetric carry chain), short kernel proofs for `1222` (3 nodes), `1211` (15 nodes), `1112` (122 nodes), and an exact 13-step trajectory check for `1587699791700303500000 → 12100000001211210000000121`.
3. **Line 1 + Line 3 Obstruction Package:** Universal arbitrary-$M$ filling, $m = 6$ closure-based window obstruction (`t = 156`), Exact Parity-Carry Identity, `W × W` unconditional 2-step witness theorem, and the 138-seed Width-2 Interior No-Go Theorem (using linear-time `chainOK` to keep Lean kernel checking fast).

### Most Promising Next Mathematical Experiments
1. **3-Step Center-Collision Automaton ($d = 3$, ~85k states) + Width $k = 6..8$ Sweep:** At $d = 1 \to 2$ dead states jumped from 2.3% to 24.6% and closed `275` (`2750`); computing $d = 3$ co-reachability and sweeping $k = 6..8$ across P196's remaining open `nodecap`/`cycle` cells (especially the remaining 11 of the 13 famous width-7 cycle-obstructed 3-digit prefixes: `138, 198, 248, 398, 626, 710, 716, 790, 911, 936, 952`) is almost guaranteed to close hundreds more open P196 prefixes.
2. **Injecting Center-Collision Co-Reachability into the Local Backward Energy Search (`LYC-019` / `LYC-020`):** The local repo's `credit_chains.py` scans fixed-length rows; replacing fixed-length scans with our length-independent co-reachability automaton augmented with credit deficits could prune spurious nonpositive-energy completions across all widths simultaneously.
3. **Unbounded Depth for Case II (`1210^a 121121 0^a 121`):** Use a SAT/CP-SAT solver (fixing `a = 9, 11, 13` with exact full-length constraints) to decide whether Case II first-hit depth grows linearly to $\infty$ (depth 17, 21, 25, ...) or hits a finite ceiling.

---

## First Place an Independent Reviewer Should Try to Break Our Argument

1. **Short-width boundary condition ($L_w < 2k$) in the Center-Collision Wave Automaton (`evidence/center_collision_results.json`):**
   - Our 1-step and 2-step Center-Collision pruning assumes the scanned prefix columns $0, \dots, k - 1$ lie strictly on the left half of the predecessor (i.e., $L_x \ge 2k$ for 1-step, $L_w \ge 2k$ for 2-step). Indeed, during our own soundness self-test, the 4-digit seed `1000 → 1001 → 2002` ($L_w = 4 < 8$) failed the $k = 4$ two-step filter because the center fell at $i = 2 < 4$.
   - **Check to run:** Verify that for every one of our 135 claimed exclusions on the 196 orbit, the width threshold ($L(x_{t - d}) \ge 2k$, which holds on 196 for all $t - d \ge 19$ since $L(x_{19}) = 11 > 2 \cdot 5$) plus the maximum rank ($\le 34$) gives $t \le 19 + 34 + 2 = 55 \le 100$, and confirm no off-by-one error exists between $L_w \ge 2k$, $L_x \ge 2k$, and $L_y \ge 2k + 1$ when $g_1 = 0$ or $g_2 = 0$, as well as verifying that none of the 135 prefixes lies in `ValidOverflowPrefix4`.
2. **Exact center-acceptance logic for odd $L_w$ with $g_1 = 1$ in `build_2step_coreach` (`experiments/center_collision_power_test.py`):**
   - When $L_w = 2m + 1$ is odd and $g_1 = 1$, $L_x = 2m + 2$ is even, so Step 2 must still process the innermost pair $p_m(x)$ as a normal pair before checking even center acceptance of $x \to y$. We tested this against 3,631 real two-step Free hits with overflows (0 misses), **but** an independent reviewer should verify every edge case of the four parity/overflow combinations $(L_w \bmod 2, g_1, g_2)$ directly by enumerating *all* full-length exact 2-step Free transitions at $L_w = 8, 9, 10$ before trusting any of the 16 two-step-only closures (such as `2750`).
3. **Wait-before-trusting `lean/` drafts:** Remember the four `.lean` files in `lean/` were **not** kernel-verified to completion (`Line3CarryWitnesses.lean` timed out on a multi-disjunction `omega` call in `special_predecessor_structure`, and `Line1`/`Line2`/`Line3BlockNoGo` were canceled per user instruction). Treat them strictly as unverified drafts until compiled with `lake env lean` and axiom-audited.
