# Handoff: Mixed-Seam Prefix & Broadened Periodic-Wave Investigation

**Run path:** `.\research\agent_results\mixed-seam-prefix\2026-12-16_1710_agent`\
**Date:** 2026-12-16 (America/Sao_Paulo)\
**Outcome:** **OPEN** — No decimal Lychrel witness was found. Primary mixed-seam exact coverage was extended by **7 widths** (from `n = 10` to **`n = 17`**, `1.87 × 10^9×` exact MITM compression over `5.32 × 10^{16}` pilot candidates, ALL clocks `b >= 1`) plus **all 8 starting phases through `n = 15`**, **8 new mathematical theorems** (7 all-width `n >= 1` impossibility proofs + 1 exact Geometry-2 mod-9 outer-shell theorem) were proved and audited, and the exact **`+9` carry-absorption cone** mechanism separating rigid from non-rigid base-10 waves was identified.

---

## 1. Strongest Results (with Precise Quantifiers)

### A. Primary Target (`w5_I0`, `C_0 = [11,14,12,14,11]`, `frames = 24b`) — Exact Exhaustive Coverage
Using exact overlapping meet-in-the-middle `LeftCore[L1] ⋈ RightDP[L2]` (100% sound for every width `n >= max(L1, L2)` and **every clock `b >= 1`**):
- **Verified Empty — Phase 0 (`t_0 = 0`), `1 <= n <= 17`, ALL `b >= 1`:** Zero prefixes of length `n <= 17` survive frame 12 (i.e. `0` survive into frame 13, vs 24 frames required for `b = 1`).
  - `LeftCore[11]` (`2,410,282` words, `3.93e-7` of `19^{10}`) audited to contain all 12 periodic-exterior growth-phase prefixes (`Exterior(0,1,2)` × `t = 0,2,4,6`, `experiments/audit_leftcore11.cjs`).
  - `RightDP[10][0]` (`1,516,356` words, `2.47e-7` of `19^{10}`) cross-verified digit-for-digit between Python and Node.js through `L = 7` (`7,400`), audited against `EXCEPTIONAL_DYNAMICS.md` §5, and cross-checked at `n = 16` (`L1=10,L2=9` vs `L1=11,L2=10`: both yield `0` surviving frame 12).
  - At `n = 17`, `28,419,666` joined candidates (`745.9s`, `1.87e9×` reduction vs `53.2` quadrillion pilot tree; `1.07e12×` vs raw `19^{16}`) yielded `128` prefixes reaching frame 12 with valid `port_X` and `0` surviving frame 12. Best representative `[17,6,11,2,12,10,15,13,5,7,5,7,1,8,6,4,7]` was independently replayed in Python `research.mixed_seam.cap()` (succeeds frames `0..11`, enters frame 12 with `last = 11`, fails `central sum`).
- **Verified Empty — ALL 8 Starting Phases (`t_0 in {0..7}`), `1 <= n <= 15`, ALL `b >= 1`:** Zero witnesses; maximum `max_frame_with_port_X` across all 8 phases at `n = 15` is `13` (at `t_0 = 6`, still 11 frames short of 24).
- **Important Quantifier Note:** These finite-width exclusions do **not** rule out primary `w5_I0` at widths `n >= 18` (phase 0) or `n >= 16` (`t_0 = 1..7`). Notably, `max_frame(n)` grows steadily (`4, 5, 7, 8, 9, 11, 11, 12` for `n = 10..17` at `t_0 = 0`), consistent with needing `n >= 22..30` merely to survive 24 frames.

### B. Eight New Proven Theorems (`proofs/THEOREM_W1_ALLWIDTH.md`, `proofs/THEOREMS_ALLWIDTH_AND_STRUCTURE.md`)
1. **Theorem 1 (`w1_C0 = [9,0,9,18]`, verified deterministically without SAT):** No finite physical prefix of **any** width `n >= 1` can enter `w1_C0` at **any** clock `b >= 1`, **any** phase, or even **aperiodically** (`RightDP[7]` collapses to `|V[7][0]| = 4` + converse decoupling `good=4, bad=0` + infinite descent; `experiments/verify_w1_allwidth_proof.py`).
2. **Theorems 2a–2b (`w2_C11 = [9,1,1,9,17,17]` at `P = 12` (`b = 1`) AND `P = 24` (`b = 2`)):** No finite prefix of **any** width `n >= 1` exists (Z3 `QF_BV` strip rigidity UNSAT across all 6/6 spatial phases at `free = 8`, with mandatory true-wave SAT positive control, plus exhaustive small-`n` physical verification `n = 1..7 × rot = 0..5` and MITM `n = 1..14`).
3. **Theorem 3 (`L4_4_2 = [4,2,2,4]`, `P = 8`):** All widths `n >= 1` UNSAT (4/4 spatial phases at `free = 8` + 28/28 small-`n`).
4. **Theorem 4 (`L4_14_16 = [14,16,16,14]`, `P = 8`):** All widths `n >= 1` UNSAT (4/4 spatial phases at `free = 8` + 28/28 small-`n`).
5. **Theorem 5 (`L3_18_0 = [18,0,18]`, `P = 12`):** All widths `n >= 1` UNSAT (3/3 spatial phases at `free = 8` + 21/21 small-`n`).
6. **Theorem 6 (`L5_17_3 = [17,3,14,3,17]`, `P = 20`):** All widths `n >= 1` UNSAT (5/5 spatial phases at `free = 6` + 25/25 small-`n`).
7. **Theorem 7 (`L5_1_15 = [1,15,4,15,1]`, `P = 20`):** All widths `n >= 1` UNSAT (5/5 spatial phases at `free = 6` + 25/25 small-`n`).
8. **Theorem 8 (Geometry 2 `research/alternating_center.py` Exact Outer-Shell Theorem):** Out of all `19^{15} = 1.518 × 10^{19}` 15-entry outer shells `core[0..14]` for `reduced_pair(i, core)` (`|core| >= 30`), **exact finite-automaton enumeration** proves there are exactly **1,600** (`i = 0`) and **2,560** (`i = 1`) shells triggering `v >= 1`, and **0** of them have any non-mod-9 difference from `B_i[0..14]` (every repeat-stripping event is strictly a `±9` carry-erased lift of `B_i[0..14]`; `experiments/verify_geom2_mod9_theorem.py`).

### C. Structural Discovery: Universal `+9` Carry-Absorption Cones & Primary `w5_I0` (`b = 1`) Anatomy
- **Why Class II waves resist strip rigidity:** Whenever `p[j] in {1..8}` sits left of `p[j+1] in {10..17}`, lifting `p[j] -> p[j] + 9` decreases `d_hi[j]` by 1 and increases `d_lo[j+1]` by 1 while keeping `f_out[j+1] = 1`, leaving `q[j+1]` and **every column `>= j+1`** 100% invariant while opening a backward-in-time causal cone leftward.
- **Primary `w5_I0` (`P = 48`, `b = 1`) exact 2-orbit strip structure (`experiments/w5_b1_all_pins.py`, `experiments/inspect_plus9_defects.py`):**
  - Even spatial pins (`pin in {0,2,4,6,8,10}`): `34/48` slices UNSAT at `free = 5..8`; `14/48` SAT (unique alt per slice, incl. birth-law alias `q = 14 ≡ 9 (mod 5)` at `t = 11`).
  - Odd spatial pins (`pin in {1,3,5,7,9,11}`): **`46/48` slices UNSAT at `free = 8`**; ONLY `2/48` slices survive (`t = 13: 6 -> 15` next to `12`, and complement `t = 37`, shifted `-8 mod 24` across odd pins). At `free = 9`, this launches anti-periodic `+9/-9` pulses at `(t=13, col 8)`, `(t=21, col 6)`, `(t=37, col 8)`, `(t=45, col 6)` matching the wave's `-2 cols / 8 pairs` drift speed while leaving exact wave gaps at `t = 16, 40`.
  - **Implication:** Pure one-sided local strip rigidity (without left physical-edge constraints) is unlikely to rule out Class II waves (`w5_I0`, `w2_C33`, `L4_2_10`, `w7_A/B`, `w3_C0_14_0`), because they genuinely admit non-wave periodic left half-lines driven by `+9` cones.

### D. Complete Broadened Classifications, Exact MITM, and Z3 Bridge Coverage
- **Complete census of reset-only complementary mixed-seam waves (`w = 1..7`):** `w = 1` (`w1_C0`, Theorem 1), `w = 2` (`w2_C11` Theorem 2; `w2_C33`, `w2_C1515`), `w = 3` (`w3_C0_14_0`), `w = 4, 6` (empty), `w = 5` (primary `w5_I0`), `w = 7` (`w7_A`, `w7_B`).
  - `w7_A` & `w7_B` (`minF = 16`): verified empty `n = 1..15` across BOTH phases (`w7_A t0=1 n=15` reached **`maxF = 14`**, only 2 frames short of `minF = 16`!).
  - `w2_C33` & `w2_C1515` (`minF = 6`): verified empty `n = 1..15` (`maxF = 10` without return).
  - `w3_C0_14_0` (`minF = 24`): verified empty across ALL 12 starting phases `n = 1..17` (and **`n = 18`** on `t0 = 0, 5, 6, 11`, `maxF <= 11`).
- **Complete census of ALL `ring_pair` periodic waves (symmetric AND asymmetric, zero-9 AND mixed-9) for `L = 1..5`** (`evidence/all_rings_L1_5.json`) plus `L = 10` anti-periodic (`w = 4` internal-9 waves `L10_w4_A`, `L10_w4_B`): 12/15 short asymmetric waves (`P_ret <= 12`) are strip-rigid UNSAT in both orientations (incl. `[1,11,17,7]` at `P = 4, 8`); non-rigid waves (`L4_2_10`, `L4_16_8`, `L5_1_7`, `L10_w4_A/B`, `[9,6,12]`, `[18,2,16]`, `[15,5,1,7,8]`) verified UNSAT on direct physical edges up to `n = 8..12`.
- **Pre-constrained Z3 Exterior bridges (distinguishing `solver_unsat` vs `partial`/`timed_out`):**
  - `Exterior(0) -> PRIMARY w5_I0` (`P = 48`, all 12 spatial × 4 time phases): `M = 2`: `159/160 UNSAT (1 unk)`; `M = 3`: `115/160 UNSAT (45 unk)`; `M = 4`: `0/160 UNSAT (160 unk)` (`0 SAT`).
  - `Exterior(0) -> w7_A` (`P = 32`, all 16 spatial × 4 time phases): `M = 2`: `157/160 UNSAT (3 unk)`; `M = 3`: `85/160 UNSAT (75 unk)` (`0 SAT`).
  - `Exterior(0,2) -> w2_C33 & w2_C1515` (`P = 12`, `M = 2..7`): `2,082 UNSAT, 30 unk, 0 SAT`.
  - `Exterior(0) -> L4_2_10` (`P = 8`, `M = 2..5`): `1,278/1,280 UNSAT, 2 unk, 0 SAT`.
  - `Exterior(0,2) -> L10_w4_B` (`P = 20`, partial before cancel): `ex=0 M=2..4` `277/300 UNSAT (23 unk)`, `ex=2 M=2` `240/240 UNSAT`.
- **Geometry 2 (`reduced_pair`):** Exhaustive check of all `419,922` legal symmetric centers `L = 0..8` (both phases, 48 steps) + all `4,160` exact `v >= 1` shells (len 30–31, 60 steps): `0` cycles (`evidence/alternating_center_search.json`).
- **Heuristic SA (strictly non-exhaustive):** `w2_C33` `F = 6` stalled at `ham = 10` (`n = 14`); primary `w5_I0` `F = 24` stalled at `ham = 53..56` (`n = 40..56`) due to the ~65-column chaotic light cone.

---

## 2. Primary Near-Misses Preserved (with Exact Failure Traces)
- **Primary `w5_I0`, `t_0 = 0`, `n = 17`:** `[17,6,11,2,12,10,15,13,5,7,5,7,1,8,6,4,7]` — passes `cap()` cleanly for frames `0..11` (growing to length 29, `last = 11`), enters frame 12 and fails `central sum` (`cur[-3:] = [15, 16, 11]`).
- **Primary `w5_I0`, `t_0 = 6`, `n = 15`:** reaches frame 13 with valid `port_X` (highest frame survival across all 8 phases at `n <= 15`; recorded in `evidence/mitm_primary_all8phases_n10_15.json`).
- **`w7_A`, `t_0 = 1`, `n = 15`:** reaches frame 14 (`maxF = 14` vs `minF = 16`, recorded in `evidence/mitm_alt_mixed_waves.json` — closest non-primary mixed-seam near miss!).

---

## 3. Evidence, Audit & Reproduction Commands

All files live strictly inside `.\research\agent_results\mixed-seam-prefix\2026-12-16_1710_agent\`:
- `coverage.jsonl` — 113 machine-generated rows distinguishing `verified_empty`, `solver_unsat`, `partial`, `timed_out`, and `heuristic`.
- `proofs/THEOREM_W1_ALLWIDTH.md` & `proofs/THEOREMS_ALLWIDTH_AND_STRUCTURE.md` — full theorem statements and proof reductions.
- `evidence/` — 25 JSON evidence files (`pilot_audit.json`, `mitm_n10_15.json`, `mitm_primary_n16.json`, `mitm_primary_n17_L11R10.json`, `mitm_primary_all8phases_n10_15.json`, `mitm_alt_mixed_waves.json`, `mitm_w3_C0_14_0.json`, `all_phases_rigidity_audit.json`, `w5_b1_all_pins.json`, `plus9_defect_anatomy.json`, `geom2_shell_theorem.json`, `alternating_center_search.json`, `all_rings_L1_5.json`, `asymmetric_L3_5_hunt.json`, `z3_phys_short_waves.json`, `z3_bridge_primary_w5_and_w7.json`, etc.).
- `checkpoints/` — `left_core_L6.json`, `left_core_L7.json`, `left_core_L8.json`.

**Software & Environment:** Python 3.14, Z3 5.5.0 (`.tmp/lyc48solver`), Node.js v24.14.0 (Windows sandbox; `rustc` lacked `link.exe`, so Node.js V8 typed-array kernels were used throughout). Total compute: ~2.5 hours wall-clock across 2–4 local threads, < 1.5 GB peak RAM.

**Key Reproduction Commands** (run from `.`):
```powershell
# Baseline reference checks
python -B -m research.check_seam_witness --control
python -B -m unittest tests.test_exceptional_dynamics tests.test_three_boundary
python -B -m research.seam_linear

# Audit Theorem 1 (deterministic), Theorems 2-7 (all spatial phases + small-n), and Theorem 8
python -B research\agent_results\mixed-seam-prefix\2026-12-16_1710_agent\experiments\verify_w1_allwidth_proof.py
python -B research\agent_results\mixed-seam-prefix\2026-12-16_1710_agent\experiments\audit_all_phases_rigidity.py
python -B research\agent_results\mixed-seam-prefix\2026-12-16_1710_agent\experiments\verify_geom2_mod9_theorem.py

# Audit LeftCore[11] (12/12 periodic exterior prefixes) and replay Primary n = 16..17 MITM (~13 min)
node --max-old-space-size=4096 research\agent_results\mixed-seam-prefix\2026-12-16_1710_agent\experiments\audit_leftcore11.cjs
node --max-old-space-size=4096 research\agent_results\mixed-seam-prefix\2026-12-16_1710_agent\experiments\exact_mitm_n17.cjs
```

---

## 4. Remaining Gaps & Exact Next Priorities to Resume
1. **Hottest immediate witness check (`w7_A t_0 = 1` at `n = 16`):** `w7_A` already hit `maxF = 14` (only 2 frames short of `minF = 16`) at `n = 15`. Joining `LeftCore[11] ⋈ RightDP[10]` for `w7_A t_0 = 1` at `n = 16` will test the first width likely to reach frame 16 in ~5 minutes.
2. **Primary `w5_I0` exact frontier (`n = 18`):** Build `RightDP[11][0]` (`~8M` words) or shard `LeftCore[11] ⋈ RightDP[10]` across `ov = 3` (or build `LeftCore[12]` via external sort/sharding) to push primary `w5_I0` to `n = 18` (`~500M` joined candidates, ~2 hours single-threaded or ~20 min multi-threaded in Node worker threads).
3. **Splicing the 1,104-node `GSGSGSGS` subshift (`base10_gsgsgsgs_cycles.json`) into Class II waves:** We only tested the two 20-cycles `Exterior(0)` and `Exterior(2)` as left boundaries; the girth-48 1,104-node subshift (`\lambda = 1.0535`) has exponentially many valid left periodic tails that can be encoded directly into Z3 as a finite-automaton left boundary bridging into `w2_C33`, `L4_2_10`, `w7_A`, or primary `w5_I0`!
4. **Deciding all widths for fixed `b = 1` (Workstream 2):** Because Class II waves admit `+9` carry-absorption cones on the right, any all-width decision procedure for `w5_I0` (`b = 1`) must couple both boundaries simultaneously (e.g., bidirectional co-reachability / IC3 / PDR over the 48-pair strip with physical left boundary `A[0] = 17` and right boundary `I_0^inf`, pre-locked by the proven `46/48` odd-pin constraints).
