# Mixed-Seam Prefix Investigation — Progress Log (Final)

**Run directory:** `.\research\agent_results\mixed-seam-prefix\2026-12-16_1710_agent`\
**Started:** 2026-12-16 17:10 (America/Sao_Paulo)\
**Completed:** 2026-12-16 20:10 (America/Sao_Paulo)\
**Status:** **OPEN** (no decimal Lychrel witness found; exhaustive frontier pushed from `n = 10` to `n = 17` on primary `w5_I0` + all 8 phases `n = 1..15`, plus 8 new proven theorems and complete wave classifications). See `HANDOFF.md` for full summary.

---

## 1. Primary Target (`w5_I0`, ALL clocks `b >= 1`) — Exact Exhaustive Coverage
- **Exact Left-Prefix Recurrent Core (`LeftCore[11]`):** `2,410,282` words (out of `19^{10} = 6.13e12`, `3.93e-7`), built in `15.6s` in Node.js and independently audited (`audit_leftcore11.cjs`: 12/12 periodic exterior prefixes across `Exterior(0,1,2)` × all 4 growth phases verified inside `LeftCore[11]`).
- **Exact Right-Suffix Survival DP (`RightDP[10][0]`):** `1,516,356` words (`2.47e-7` of `19^{10}`), cross-verified digit-for-digit between Python and Node.js through `L = 7` and against `EXCEPTIONAL_DYNAMICS.md` §5.
- **Phase 0 (`t0 = 0`), `n = 1..17` (ALL `b >= 1`): VERIFIED EMPTY.**
  - `n = 1..10`: pilot audited via Python `cap()` (`evidence/pilot_audit.json`), `LeftCore[8] ⋈ RightDP[9]` (4 candidates at `n=10`, `max_frame = 4`), Z3 `k=6` UNSAT.
  - `n = 11..15`: `70`, `1,816`, `39,190`, `768,146`, `922,342` joined candidates (`max_frame = 5, 7, 8, 9, 11`).
  - `n = 16`: `17,399,604` (`L1=10,L2=9`, `312.7s`) cross-checked by `1,513,746` (`L1=11,L2=10`, `23.0s`); `max_frame_with_port_X = 11` (`0` survive frame 12).
  - **`n = 17`:** **`28,419,666` joined candidates (`L1=11, L2=10, ov=4`, `745.9s`, `1.87 BILLION ×` reduction vs `53.2 QUADRILLION` pilot tree and `1.07 TRILLION ×` vs raw `19^{16}`) — `max_frame_with_port_X = 12` (128 reach frame 12 with `port_X`; best `[17,6,11,2,12,10,15,13,5,7,5,7,1,8,6,4,7]` audited via Python `cap()`: enters frame 12 and fails `central sum`; `0` survive frame 12).**
- **ALL 7 Other Starting Phases (`t0 = 1..7`), `n = 1..15` (ALL `b >= 1`): VERIFIED EMPTY.**
  - Probing up to phase-0 equivalent width `n = 22`; best `max_frame_with_port_X` at `n = 15` is `13` (`t0 = 6`, still 11 frames short of 24).
- **Pre-locked `Exterior(0) -> PRIMARY w5_I0` (`P = 48`, all 12 spatial phases × 4 time phases):** `M = 2`: `159/160 UNSAT` (`1 unk`); `M = 3`: `115/160 UNSAT` (`45 unk`); `M = 4`: `160/160 timed_out` (`0 SAT`).

## 2. Structural Discovery & Primary `w5_I0` (`P = 48`, `b = 1`) Strip Anatomy
- **2-Orbit Spatial Shift Symmetry verified across `pin = 0..5` (`w5_b1_all_pins.py`):**
  - Even `pin in {0,2,4,6,8,10}`: `34/48` slices UNSAT at `free = 5..8`; `14/48` SAT (unique alt per slice, incl. `q = 14 ≡ 9 (mod 5)` birth-law alias).
  - Odd `pin in {1,3,5,7,9,11}`: **`46/48` slices UNSAT at `free = 8`**; ONLY `2/48` SAT (`t = 13: 6 -> 15` next to `12` and complement `t = 37`, shifted `-8 mod 24` across odd pins).
- **Universal `+9` Carry-Absorption Cone Mechanism (`inspect_plus9_defects.py`):** Identified the exact gauge invariance explaining why Class II waves (`w5_I0`, `w2_C33`, `L4_2_10`) resist local one-sided strip rigidity while Class I waves collapse. On `w5_I0 pin=1 free=9`, the `+9` defect launches anti-periodic pulses at `(t=13, col 8)`, `(t=21, col 6)`, `(t=37, col 8)`, `(t=45, col 6)` matching the wave's `-2 cols / 8 pairs` translation speed while leaving exact wave gaps at `t = 16, 40`.

## 3. Eight Proven Mathematical Theorems (`proofs/THEOREM_W1_ALLWIDTH.md`, `proofs/THEOREMS_ALLWIDTH_AND_STRUCTURE.md`)
- **Theorem 1 (`w1_C0 = [9,0,9,18]`):** ALL widths `n >= 1`, ALL clocks `b >= 1`, ALL phases, EVEN APERIODICALLY impossible (deterministic `RightDP[7]` collapse `|V| = 4` + converse decoupling + infinite descent).
- **Theorems 2–7 (100% All-Spatial-Phase + Small-`n` Base `Z3 QF_BV` UNSAT with true-wave positive control):**
  - `w2_C11` (`[9,1,1,9,17,17]`): ALL `n >= 1` at `P = 12` (`b = 1`, 6/6 phases + 42/42 small-`n`) **AND** `P = 24` (`b = 2`, 6/6 phases + MITM `n=1..14`).
  - `L4_4_2` (`[4,2,2,4]`, `P = 8`), `L4_14_16` (`[14,16,16,14]`, `P = 8`), `L3_18_0` (`[18,0,18]`, `P = 12`), `L5_17_3` (`[17,3,14,3,17]`, `P = 20`), `L5_1_15` (`[1,15,4,15,1]`, `P = 20`): ALL `n >= 1` proven UNSAT across every spatial phase and small-`n` rotation.
- **Theorem 8 (Geometry 2 `alternating_center.py`):** Out of all `19^{15}` 15-letter outer shells for `reduced_pair(i, core)`, **100%** of the exact `1,600` (`i=0`) and `2,560` (`i=1`) `v >= 1` shells are pure `±9` mod-9 lifts of `B_i[0..14]` (`0` non-mod-9 shells exist).

## 4. Broadened Wave Classifications & Exhaustive Searches
- **Reset-only complementary mixed-seam waves (`w = 1..7`) completely classified** (`mixed_waves_catalog.json`):
  - `w7_A` & `w7_B` (`minF = 16`): BOTH phases `n = 1..15` verified empty (`w7_A t0=1 n=15` reached `maxF = 14`, 2 frames short of 16); `Exterior(0) -> w7_A` `M = 2`: `157/160 UNSAT`, `M = 3`: `85/160 UNSAT` (`0 SAT`).
  - `w2_C33` & `w2_C1515` (`minF = 6`): `n = 1..15` verified empty (`maxF = 10` without return); `Exterior(0,2)` bridges `M = 2..7`: `2,082 UNSAT, 30 unk, 0 SAT`.
  - `w3_C0_14_0` (`minF = 24`): ALL 12 starting phases `n = 1..17` (and `n = 18` on `t0 = 0,5,6,11`) verified empty (`maxF <= 11`).
- **All `ring_pair` cycles (symmetric AND asymmetric, zero-9 AND mixed-9) completely classified for `L = 1..5`** (`all_rings_L1_5.json`, plus `L = 10` anti-periodic `w = 4` internal-9 waves): 12/15 short asymmetric waves (`P_ret <= 12`) are strip-rigid UNSAT in both orientations (incl. `[1,11,17,7]` at `P = 4, 8`); remaining non-rigid symmetric/asymmetric waves checked via direct physical Z3 (`n <= 10..12` UNSAT) and `Exterior(0)` bridges (`L10_w4_B` `517/540 UNSAT`).
- **Geometry 2 (`reduced_pair`):** All `419,922` legal symmetric centers `L = 0..8` (both phases, 48 steps) verified cycle-free (`alternating_center_search.json`).

## 5. Active Tasks & Next Restart Command
- **Active background tasks:** None (all runs completed cleanly; `coverage.jsonl` has 113 rows).
- **Exact next primary frontier:** `n = 18`, phase 0, `w5_I0` (`LeftCore[11] ⋈ RightDP[11]` or sharded `LeftCore[12] ⋈ RightDP[10]`), plus `w7_A t0 = 1 n = 16` (`maxF` already `14/16` at `n = 15`).
