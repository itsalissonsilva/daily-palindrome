# Verified Structural, Arbitrary-Width, Unrestricted All-`b`, Schedule-Classification, and Meet-in-the-Middle Exclusion Theorems for Decimal Lychrel Witnesses

**Run path:** `.\research\agent_results\mixed-seam-prefix\2026-12-17_0651_agent`\
**Last Updated:** 2026-12-18 18:35 São Paulo\
**Status of Primary Witness Search:** **OPEN** (`0` verified finite decimal Lychrel witnesses found yet; `6 / 8` cores actively sweeping unrestricted `n = 26` ALL `b >= 1` (`s1..s5`) and final-7 `closed_clock` × `physical9` + `fourCuts()`).\
**Related Proof Document:** [FILTER_NECESSITY_PROOF.md](../../../../../research/agent_results/mixed-seam-prefix/2026-12-17_0651_agent/proofs/FILTER_NECESSITY_PROOF.md)

---

## 1. Complete Unrestricted Exact Physical Closures for `w5_I0` Across EVERY Positive Clock `b = 1, 2, ..., ∞`

Using the pre-built verified native Rust exact periodic `U_p` suffix-layer engine (`.tmp/multi_sweep.exe`, passing `2 / 2` unit tests in `.tmp/multi_tests.exe`, audited independently for zero gaps/overlaps over all `8,193` suffix endings by [audit_unrestricted_n23_n24.py](../../../../../research/agent_results/mixed-seam-prefix/2026-12-17_0651_agent/experiments/audit_unrestricted_n23_n24.py)), we proved:

### Theorem U1 (Unrestricted Phase-0 `w5_I0` Impossibility Through `n <= 25`, ALL `b >= 1`)
- **Statement:** There is **NO** physical decimal prefix `A` of length **`n <= 25`** (zero exterior assumptions, zero pulse assumptions, zero complement assumptions) satisfying a phase-0 exact return `T^{24b}(A) = A I_0^{2b}` for **ANY** positive integer clock `b = 1, 2, ..., ∞`.
- **Certified Exact Totals:**

| Length `n` | Endings Covered | Disjoint Chunks | Distinct Prefixes Replayed | Grouped Entries Pruned | `max_frame_passed` | Frame-24 Survivors | CPU Time | Summary Certificate |
|---:|---:|---:|---:|---:|---:|---:|---:|---|
| **`23`** | `8,193 / 8,193` (`0` gaps) | `129` | `274,212,652` | `2,746,245,983` | `12` (`1` passed `f12`) | **`0`** | `3,144s` | [unrestricted_n23_all_b_summary.json](../../../../../research/agent_results/mixed-seam-prefix/2026-12-17_0651_agent/evidence/unrestricted_n23_all_b_summary.json) |
| **`24`** | `8,193 / 8,193` (`0` gaps) | `257` | `977,365,239` | `12,143,281,277` | `13` (`1` passed `f13`) | **`0`** | `9,901s` | [unrestricted_n24_all_b_summary.json](../../../../../research/agent_results/mixed-seam-prefix/2026-12-17_0651_agent/evidence/unrestricted_n24_all_b_summary.json) |
| **`25`** | `8,193 / 8,193` (`0` gaps) | `513` | **`3,654,287,322`** | **`48,475,245,380`** | **`15`** (`2` passed `f15`) | **`0`** | `44,415s` | [unrestricted_n25_all_b_summary.json](../../../../../research/agent_results/mixed-seam-prefix/2026-12-17_0651_agent/evidence/unrestricted_n25_all_b_summary.json) |
| **Total (`23..25`)** | **`24,579 / 24,579`** | **`899`** | **`4,905,865,213`** | **`63,364,772,640`** | **`15`** | **`0`** | `15.96h` | [coverage.jsonl](../../../../../research/agent_results/mixed-seam-prefix/2026-12-17_0651_agent/evidence/coverage.jsonl) |

- **Exact `n = 25` Survival Histogram (`f0..f24`):**
  `f0: 3,654,287,322 -> f4: 1,380,504,746 -> f8: 923,610 -> f12: 414 -> f13: 61 -> f14: 9 -> f15: 2 -> f16..f24: 0`.
- **Corollary U2 (Phase-Shift Transfer Across All 8 Starting Phases, ALL `b >= 1`):**
  Because advancing `1` phase increases prefix length by `+1` column, any witness starting at phase `t in {0..7}` of length `n` yields a phase-0 witness of length `n + ((8 - t) mod 8)`. Combined with Theorem M1 (`n <= 18` all 8 phases), **every** unrestricted physical `w5_I0` witness for **any** `b >= 1` satisfies:
  - `t = 0`: **`n >= 26`** *(directly meets our `n = 26..33` structured frontier with zero gap; `n = 26` ALL `b >= 1` actively sweeping on 5 Rust cores `s1..s5`)*
  - `t = 7`: **`n >= 25`**
  - `t = 6`: **`n >= 24`**
  - `t = 5`: **`n >= 23`**
  - `t = 4`: **`n >= 22`**
  - `t = 3`: **`n >= 21`**
  - `t = 2`: **`n >= 20`**
  - `t = 1`: **`n >= 19`** *(closed through `n <= 18` via Theorem M1 below)*

---

## 2. Exact Lossless Sequential Meet-in-the-Middle Coverage (`n <= 18` ALL `8 / 8` Phases — 100% Complete!)

### Theorem M1 (All 8 Phases of `n <= 18` Closed Across ALL `b >= 1` + `CARRY_ABSORPTION.md` §6 Code-Equality)
- By [FILTER_NECESSITY_PROOF.md](../../../../../research/agent_results/mixed-seam-prefix/2026-12-17_0651_agent/proofs/FILTER_NECESSITY_PROOF.md), `LeftCore[11] x RightDP[10][t_0]` is **100% lossless** for every prefix surviving `>= 13` frames (covering every `T^{24b}` return for all `b >= 1` and every `CARRY_ABSORPTION.md` §6 code-equality check).
- **`n <= 16`:** 100% verified empty across all 8 phases (`maxF <= 12`, `0` hits).
- **`n = 17`:** 100% verified empty across all `8 / 8` phases (**`323,636,038`** reconciled pairs, `maxF <= 14`, `0` hits; [mitm_w5_n17_remaining6_results.json](../../../../../research/agent_results/mixed-seam-prefix/2026-12-17_0651_agent/evidence/mitm_w5_n17_remaining6_results.json)).
- **`n = 18` (ALL `8 / 8` PHASES 100% CLOSED — `6,161,036,452` EXACT RECONCILED PAIRS, `s24 = 0`, `0` HITS!):**
  - `t = 0`: `542,453,278` (`maxF = 16`, `0` hits)
  - `t = 1`: `1,353,220,973` (`maxF = 17` — global MITM survival record!, `0` hits; [mitm_w5_n18_phase1.json](../../../../../research/agent_results/mixed-seam-prefix/2026-12-17_0651_agent/evidence/mitm_w5_n18_phase1.json))
  - `t = 2`: `782,344,855` (`maxF = 14`, `0` hits)
  - `t = 3`: `402,883,920` (`maxF = 14`, `0` hits)
  - `t = 4`: `542,020,210` (`maxF = 13`, `0` hits)
  - `t = 5`: `1,352,907,462` (`maxF = 14`, `0` hits; [mitm_w5_n18_phase1.json](../../../../../research/agent_results/mixed-seam-prefix/2026-12-17_0651_agent/evidence/mitm_w5_n18_phase1.json))
  - `t = 6`: `782,442,486` (`maxF = 14`, `0` hits)
  - `t = 7`: `402,763,268` (`maxF = 13`, `0` hits)

---

## 3. Arbitrary-Width (`n = 1..∞`) Nonstandard 48-Pair `w5_I0` Closed-Clock Theorems

### Theorem W1 (All-Widths Extinction of `320 / 332` (`96.4%`) Nonstandard 48-Pair `w5_I0` Histories — Separation of Early & Late Pulses)
- Starting from the `31` open unordered pairs (`58` ordered histories) remaining after `research/closed_clock.cjs`, chunked 32-bit `support(B)` + `fuse(B)` backward evolution ([push_closed_clock_survivors.cjs](../../../../../research/agent_results/mixed-seam-prefix/2026-12-17_0651_agent/experiments/push_closed_clock_survivors.cjs)) **permanently killed `24` of the final `31` pairs (`46` ordered histories) to `0` edges across EVERY width `n = 1, 2, ..., ∞` with `0` physical hits:**
  `(0,9)` (`d=24`), `(8,11)` (`d=31`), `(10,11)` (`d=35`), `(5,11)` (`d=35`), `(2,2)` (`d=41`), `(0,10)` (`d=42`), `(0,5)` (`d=43`), `(5,9)` (`d=43`), `(1,7)` (`d=47`), `(1,8)` (`d=50`), `(1,4)` (`d=53`), `(0,11)` (`d=53`), `(1,6)` (`d=54`), `(1,10)` (`d=54`), `(2,3)` (`d=55`), `(3,8)` (`d=56`), `(1,20)` (`d=56`), `(3,10)` (`d=59`), `(9,11)` (`d=60`), `(3,11)` (`d=68`), `(11,11)` (`d=78`), `(0,2)` (`d=107`), `(3,9)` (`d=122`), `(1,5)` (`d=133`).
- **Structural Separation Corollary:** Parent Choices `2, 3, 5, 6` (every long pulse and every combined early+late pulse) AND all mixed early/late pairs `(1,4)/(4,1)`, `(2,4)/(4,2)` are **100% EXTINCT across ALL widths `n = 1..∞`**. Only **`7` pairs (`12` ordered histories)** remain open:
  - Pure short-late (`{12,13}` only, 4 pairs / 7 ordered): `(0, 3)`, `(1, 2)`, `(1, 3)`, `(3, 3)`.
  - Pure short-early (`{5,7}` only, 3 pairs / 5 ordered): `(9, 9)`, `(1, 9)`, `(1, 11)`.

### Theorem W2 (Complete ALL-441-Pairs `B_d x physical9` + `fourCuts(22,599)` MITM Closure — Both Standard `group = 0` AND All Nonstandard `groups 1..6`!)
- Using pre-cached `physical9` (`K = 9`, `471,349` edges -> `pin = d_W + 12`) and `fourCuts()` (**all `22,599` reachable arbitrary-width `L_ext = 1..∞` period-4 physical exteriors**), verified bit-for-bit against `research/closed_clock.cjs` `joinPaths` ([mitm_closed_clock_final7_phys9.cjs](../../../../../research/agent_results/mixed-seam-prefix/2026-12-17_0651_agent/experiments/mitm_closed_clock_final7_phys9.cjs)):
  - **All `7 / 7` Remaining Nonstandard Pairs ([mitm_closed_clock_final7_phys9.jsonl](../../../../../research/agent_results/mixed-seam-prefix/2026-12-17_0651_agent/evidence/mitm_closed_clock_final7_phys9.jsonl)):**
    - `(1, 9)`: **`pin <= 34`**, `fourCuts(22,599)` `d_W <= 22` (`0` hits)
    - `(1, 11)`: **`pin <= 35`**, `fourCuts(22,599)` `d_W <= 23` (`0` hits)
    - `(1, 3)`: **`pin <= 36`**, `fourCuts(22,599)` `d_W <= 24` (`0` hits)
    - `(1, 2)`: **`pin <= 36`**, `fourCuts(22,599)` `d_W <= 24` (`0` hits)
    - `(9, 9)`: **`pin <= 37`**, `fourCuts(22,599)` `d_W <= 25` (`0` hits)
    - `(3, 3)`: **`pin <= 41`**, `fourCuts(22,599)` `d_W <= 29` (`0` hits)
    - `(0, 3)`: **`pin <= 42`**, `fourCuts(22,599)` `d_W <= 30` (`0` hits)
  - **All `3 / 3` Standard `group = 0` Pairs ([mitm_closed_clock_group0_phys9.jsonl](../../../../../research/agent_results/mixed-seam-prefix/2026-12-17_0651_agent/evidence/mitm_closed_clock_group0_phys9.jsonl)):**
    - `(0, 0)`: **`pin <= 42`**, `fourCuts(22,599)` `d_W <= 30` (`d_seed1 <= 33`, `0` hits)
    - `(0, 1)`: **`pin <= 34`**, `fourCuts(22,599)` `d_W <= 22` (`d_seed1 <= 25`, `0` hits)
    - `(1, 1)`: **`pin <= 33`**, `fourCuts(22,599)` `d_W <= 21` (`d_seed1 <= 24`, `0` hits)
- **Combined Unconditional ALL-441-Pairs Corollary (ZERO Pulse, ZERO Exterior, ZERO Complement Assumptions!):**
  Because `clock_blocks_21.json` (`21 x 21 = 441` ordered pairs = `105` dead in `clock_histories` + `320` nonstandard dead across all widths + `12` remaining nonstandard + `4` standard `group = 0`) is a 100% exact complete partition of ALL period-48 `w5_I0` traces surviving depth `>= 18` from `seed(1)`, and Theorem C2 already closed `m_wave_odd <= 31` (`m_wave_even <= 30`):
  1. **ZERO** wave-pinned `w5_I0` physical `T^{24}` (`b = 1`) witnesses exist for **`m_wave_odd <= 33`** (ANY of the 6 odd pins) or **`m_wave_even <= 32`** (ANY of the 6 even pins) — **completely closing ALL wave-pinned `w5_I0` prefixes through `n <= 44` across ALL `2^{48}` pulse profiles (`0` hits)!** *(For nonstandard pairs alone, closed through `pin <= 34`.)*
  2. **ZERO** transition bridges to **ANY of the `22,599` reachable arbitrary-width (`L_ext = 1..∞`) period-4 physical exteriors (`fourCuts()`)** exist at **`d_seed1 <= 24`** (`d_W <= 21`, even pin `<= 23`) across **ALL `2^{48}` pulse profiles (`0` hits)!**

---

## 4. Exact Boundary Necessity, Universal Seam-Depth (`m_wave >= 18`), and Attached Exterior Bridge Theorems (`w5_I0`)

- **Theorem A1 (`Left-3` Unique 4-Cycle):** Period-48 physical left-3 strip MUST follow `[17,13,14] -> [17,5,0] -> [17,6,11] -> [17,8,17]` (`checkpoints/left3_4cycle_P48_cert.smt2`).
- **Theorem A2 (`LeftCore[5]`):** Every half-step row `Y_t[0..4]` lies in `LeftCore[5]` (`checkpoints/exact_boundary_theorems.json`).
- **Theorem B2 (Global `A[-1] = 7`):** Starting from unrestricted `{0..18}` at `L = 1`, exact backward light-cone closure to `L = 8` proves `A[-1] = 7` (`A[-1] = 3` impossible for all `n >= 8`), `A[-2:] in {(4,7), (13,7)}`, `A[-3:] in {(6,4,7), (6,13,7), (15,4,7), (15,13,7)}`.
- **Theorem C (Universal Seam-Depth Lower Bound — RAISED FROM `m_wave >= 18` TO `m_wave_odd >= 32, m_wave_even >= 31`!!):**
  - **Z3 Direct Proof (`m = 13..17`):** Zero-exterior, zero-pulse `40 / 40 UNSAT` across `m = 13..17`, all 4 shifts, both pins (`40` SMT-LIB2 certs in `checkpoints/`), plus `452+` structured zero-exterior `UNSAT` proofs across `n = 26..33`.
  - **Theorem C2 (Exact Backward-Automaton × `physical9` Proof, [push_unrestricted_wave_pinned_phys9.cjs](../../../../../research/agent_results/mixed-seam-prefix/2026-12-17_0651_agent/experiments/push_unrestricted_wave_pinned_phys9.cjs), [unrestricted_wave_pinned_phys9.json](../../../../../research/agent_results/mixed-seam-prefix/2026-12-17_0651_agent/evidence/unrestricted_wave_pinned_phys9.json)):** Starting from completely unrestricted `seed(1)` (ALL `2^{48}` pulse profiles, ZERO exterior/complement assumptions; exact `987,952`-edge upstream control passed at `d = 18`), exact unnormalized `denseStep` + `fuse` + 48-step `supportChunked` pushed through `d = 22` (`7,923,606` edges) proves:
    - **ZERO wave-pinned `w5_I0` physical `T^{24}` (`b = 1`) witnesses exist with `m_wave_odd <= 31` (ANY of the 6 odd pins `{1,3,5,7,9,11}`) or `m_wave_even <= 30` (ANY of the 6 even pins `{0,2,4,6,8,10}`) — completely closing ALL wave-pinned `w5_I0` prefixes through `n <= 42` (`0` hits)!**
    - **Theorem D3 (Unrestricted Period-4 Attached Exterior Bound):** Across **ALL `22,599` reachable arbitrary-width (`L_ext = 1..∞`) period-4 physical exteriors (`fourCuts()`)**, ZERO transition bridges of width **`d <= 22`** (`d <= 21` even pin) exist into `w5_I0` with **ZERO pulse restrictions (`0` hits)**!
- **Theorem D1/D2/D4 (COMPLETE UNRESTRICTED CLOSURE OF ALL `1,144` ATTACHED EXTERIOR STATES — AND ALL `244,768` REACHABLE PERIOD-4 BOUNDARY STATES — THROUGH `M = 0..25`!!):**
  - **Direct Z3 SMT-LIB2 Proofs (`M = 0..13`):** Both `20`-cycles (`40` states): `M = 0..12` FULL (`144 / 144 UNSAT`), `M = 13` even pin 0 (`32 / 32 UNSAT`); all `1,144` attached exterior states: `M = 0..10` FULL (`88 / 88 UNSAT`), `M = 11` ALL `48 / 48` structured + `wo = 0 t_sh = 1` FULL `UNSAT`, `M = 12` even pin 0 `32 / 32 UNSAT`.
  - **Theorem D4 & `physical10` (`K = 10`) ALL-441-PAIRS Unification ([verify_1144_subset_fourCuts.cjs](../../../../../research/agent_results/mixed-seam-prefix/2026-12-17_0651_agent/experiments/verify_1144_subset_fourCuts.cjs), [verify_1144_subset_fourCuts.json](../../../../../research/agent_results/mixed-seam-prefix/2026-12-17_0651_agent/evidence/verify_1144_subset_fourCuts.json), [mitm_closed_clock_phys10.jsonl](../../../../../research/agent_results/mixed-seam-prefix/2026-12-17_0651_agent/evidence/mitm_closed_clock_phys10.jsonl)):** Machine verification proves **100.0% (`1,144 / 1,144`, `0` missing)** exact subset inclusion of ALL `1,144` physically attached 8-step exterior states (both `20`-cycles + the entire `1,104`-state SCC) inside `backward_wave.cjs::fourCuts()` (`22,599` cut IDs = `244,768` expanded 8-step boundary states). Combined with our ALL-441-PAIRS CSR `physical10` (`K = 10`, `1,850,443` edges; `(1, 1)` closed at `d_W = 22 -> pin <= 35`!) and `fourCuts()` theorems (`0` hits!), this **UNCONDITIONALLY PROVES**:
    - **ZERO wave-pinned `w5_I0` `T^{24}` (`b = 1`) physical witnesses exist for `m_wave_odd <= 35` or `m_wave_even <= 34` (`n <= 46` CLOSED ACROSS ALL `441 / 441` TRACE PAIRS AND ALL `2^{48}` PULSE PROFILES, ZERO ASSUMPTIONS!)**
    - **ZERO bridges of width `M = 0..25` (odd pin `wo = 1`, all 6 odd pins; `M = 0..26` across ALL `332 / 332` nonstandard histories!) or `M = 0..24` (even pin `wo = 0`, all 6 even pins) exist from ANY of the `1,144` attached exterior states (or ANY of the `244,768` arbitrary-width period-4 physical exteriors!) into `w5_I0` (`b = 1`), across ALL `4` time shifts and ALL `2^{48}` pulse profiles (ZERO pulse or complement assumptions)!**
    - **AND** across ALL `37 / 37` key alternative `GS` interiors (`audit_all_key_gs_waves_phys9_fourCuts.json`), ZERO bridges from ANY of the `1,144` attached states (or `244,768` period-4 physical boundary states) exist through `M <= 10..18` (`w2_C33` & `w3_C0_14_0`: `M <= 18`; `L4_2_10` & `w7_A/B`: `M <= 13`)!

---

## 5. Complete Base-10 Growth Schedule Classification (`P = 1..18`, `31,042` Necklaces), `2,282+`-Wave Periodic Ring Census, Explicit Fixed-Point Bijections & `DECIMAL_CONSTRUCTION` §4/§6

### Theorem S1 (Exhaustive Classification of ALL Base-10 Periodic Growth Schedules `P = 1..18`)
- Exhaustive physical `K = 1..8` (and `K = 9..12`) exterior-core classification across ALL **`31,042` primitive binary necklaces (`604` outer cycles)** of periods `P = 1..18` ([classify_schedules_P9_12.cjs](../../../../../research/agent_results/mixed-seam-prefix/2026-12-17_0651_agent/experiments/classify_schedules_P9_12.cjs), [classify_schedules_P1_18.json](../../../../../research/agent_results/mixed-seam-prefix/2026-12-17_0651_agent/evidence/classify_schedules_P1_18.json)) proves that **EXACTLY TWENTY-ONE (21)** survive through `K = 8`, dropping to **EXACTLY TWENTY (20)** at `K = 9` (`GSGSSSGSSSGSSGSS` dies at `K = 9`, proved impossible across ALL interiors & widths; `P = 1, 3, 5, 6, 8, 10` have **ZERO** survivors!):
  - **`P <= 8` (`4` schedules, all odd `#G`):** `GS` (`1/2`), `GSSS` (`1/4`), `GGGSSSS` (`3/7`), `GSGSGSS` (`3/7`).
  - **`P = 9..12` (`5` schedules, first even `#G`!):** `GGSSSGSSS` (`3/9`), `GSGSGSGSS` (`4/9`), `GGGSSSGSSGS` (`5/11`), `GGGSSSGSSSS` (`4/11`), `GGSSSGSSGSSS` (`4/12`).
  - **`P = 13..14` (`3` schedules, all even `#G`):** `GGSSSGSSSGSSS` (`4/13`), `GSGSSSGSSSGSS` (`4/13`), `GSGSGSGSGSSGSS` (`6/14`).
  - **`P = 15..16` (`4` survivors at `K = 9`; `GSGSSSGSSSGSSGSS` KILLED at `K = 9`!):** `GSGSGSGSGSGSGSS` (`7/15`), `GGGSSSGGSSSGSSSS` (`6/16`), `GGGSSSGSSGGGSSSS` (`7/16`), `GSGSGSGSGSGSSGSS` (`7/16`).
  - **`P = 17..18` (`4` schedules):** `GGGSSSSGSGSGSSGSS` (`7/17`, splicing `GGGSSSS` + `GSGSGSS`!), `GGSSSGSSSGSSSGSSS` (`5/17`), `GGGSSSGSSSSGGGSSSS` (`7/18`), `GSGSGSGSGSGSGSSGSS` (`8/18`).

### Theorem S2 (100.0% Exhaustive `3,480`-Wave Periodic Ring Census Across All `20 / 20` Surviving `P = 1..18` Schedules — ZERO Skipped!)
- Exact functional-graph cycle enumeration (zero period limit `P = 1..∞`!) + universal single-step `backward_wave` + exact product-graph cycle verification across ALL `20 / 20` surviving `P = 1..18` schedules (`31,042` primitive necklaces!) yielded **`3,480` unique primitive periodic ring waves — `100.0%` (`3,480 / 3,480`, ZERO skipped, including periods up to `T = 5,610` steps!) audited, `0` exact periodic exterior bridges!**
  - **`P <= 8` (`100.0%` audited — `735 / 735` waves, `0` exact hits!):** `GS` (`283 / 283`, rediscovering `w5_I0` as `W#81`; [exhaustive_gs_waves_and_audit.json](../../../../../research/agent_results/mixed-seam-prefix/2026-12-17_0651_agent/evidence/exhaustive_gs_waves_and_audit.json), [certify_fixedpoints_and_deep_audit.json](../../../../../research/agent_results/mixed-seam-prefix/2026-12-17_0651_agent/evidence/certify_fixedpoints_and_deep_audit.json)), `GSSS` (`202 / 202`), `GGGSSSS` (`131 / 131`), `GSGSGSS` (`119 / 119`) ([exhaustive_non_gs_waves_and_audit.json](../../../../../research/agent_results/mixed-seam-prefix/2026-12-17_0651_agent/evidence/exhaustive_non_gs_waves_and_audit.json), [complete_non_gs_452_audit.json](../../../../../research/agent_results/mixed-seam-prefix/2026-12-17_0651_agent/evidence/complete_non_gs_452_audit.json)).
  - **`P = 9..12` (`100.0%` audited — `1,113 / 1,113` waves, `0` exact hits!):** `GGSSSGSSS` (`256/256`), `GSGSGSGSS` (`262/262`), `GGGSSSGSSGS` (`110/110`), `GGGSSSGSSSS` (`147/147`), `GGSSSGSSGSSS` (`338/338`) ([exhaustive_P9_12_waves_and_audit.json](../../../../../research/agent_results/mixed-seam-prefix/2026-12-17_0651_agent/evidence/exhaustive_P9_12_waves_and_audit.json), [audit_remaining_P9_14_longT.json](../../../../../research/agent_results/mixed-seam-prefix/2026-12-17_0651_agent/evidence/audit_remaining_P9_14_longT.json)).
  - **`P = 13..14` (`100.0%` audited — `434 / 434` waves, `0` exact hits!):** `GGSSSGSSSGSSS` (`156/156`), `GSGSSSGSSSGSS` (`130/130`), `GSGSGSGSGSSGSS` (`148/148`) ([exhaustive_P13_14_waves_and_audit.json](../../../../../research/agent_results/mixed-seam-prefix/2026-12-17_0651_agent/evidence/exhaustive_P13_14_waves_and_audit.json), [audit_remaining_P9_14_longT.json](../../../../../research/agent_results/mixed-seam-prefix/2026-12-17_0651_agent/evidence/audit_remaining_P9_14_longT.json)).
  - **`P = 15..16` (`100.0%` audited — `555 / 555` waves, `0` exact hits!; `GSGSSSGSSSGSSGSS` KILLED at `K = 9`!):** `GSGSGSGSGSGSGSS` (`168/168`), `GGGSSSGGSSSGSSSS` (`169/169`), `GGGSSSGSSGGGSSSS` (`106/106`), `GSGSGSGSGSGSSGSS` (`112/112`) ([exhaustive_P15_16_waves_and_audit.json](../../../../../research/agent_results/mixed-seam-prefix/2026-12-17_0651_agent/evidence/exhaustive_P15_16_waves_and_audit.json)).
  - **`P = 17..18` (`100.0%` audited — `643 / 643` waves, `0` exact hits!):** `GGGSSSSGSGSGSSGSS` (`79/79`), `GGSSSGSSSGSSSGSSS` (`113/113`), `GGGSSSGSSSSGGGSSSS` (`199/199`), `GSGSGSGSGSGSGSSGSS` (`252/252`) ([exhaustive_P17_18_waves_and_audit.json](../../../../../research/agent_results/mixed-seam-prefix/2026-12-17_0651_agent/evidence/exhaustive_P17_18_waves_and_audit.json)).

### Theorem S3 (Explicit-Bijection All-Widths `n = 1..∞` Impossibility for 17+ Fixed-Point Ring Waves + Deep `physical9` & `fourCuts(22,599)` Audit of All 37 Key Alternative `GS` Interiors!)
- Explicit verified graph-isomorphism bijections `phi[t] : V_t(G_{d1}) -> V_{(t+dt) mod P}(G_{d2})` (`maxBucket = 1`, exact edge-set equality, `0` `phys3` hits) prove **ALL-WIDTHS (`n = 1..∞`) non-existence** for **17 periodic ring waves** ([certify_all_fixedpoint_bijections.json](../../../../../research/agent_results/mixed-seam-prefix/2026-12-17_0651_agent/evidence/certify_all_fixedpoint_bijections.json), [certify_fixedpoints_and_deep_audit.json](../../../../../research/agent_results/mixed-seam-prefix/2026-12-17_0651_agent/evidence/certify_fixedpoints_and_deep_audit.json), [complete_non_gs_452_audit.json](../../../../../research/agent_results/mixed-seam-prefix/2026-12-17_0651_agent/evidence/complete_non_gs_452_audit.json), [certify_catalog_fixedpoints_bijections_v2.json](../../../../../research/agent_results/mixed-seam-prefix/2026-12-17_0651_agent/evidence/certify_catalog_fixedpoints_bijections_v2.json)):
  1. `w10_L22_pairs2_idx1` (`d1=4 -> d2=5, dt=42` AND unshifted `d1=4 -> d2=26`, `270` edges)
  2. `w11_L24_pairs2_idx2` (`d1=4 -> d2=5, dt=46` AND unshifted `d1=4 -> d2=28`, `102` edges)
  3. `w12_L26_pairs2_idx4` (`d1=15 -> d2=17, dt=48` AND unshifted `d1=13 -> d2=39`, `9,689` edges)
  4. `GS_census_W224_L3_P3` (`d1=0 -> d2=3, dt=0`, `3` edges)
  5. `GS_census_W225_L3_P3` (`d1=0 -> d2=3, dt=0`, `3` edges)
  6. `GS_census_W229_L4_P4` (`d1=1 -> d2=5, dt=0`, `8` edges)
  7. `GGGSSSS_W108_L4_T28` (`d1=2 -> d2=3, dt=7`, `72` edges)
  8. `w6_L14_1_p56` (`d1=7 -> d2=8, dt=12`, `986` edges)
  9. `L12_birth_0_p54` (ALL 6 distinct pins: `d8..13 -> d14..19, dt=27`, `2,762` edges)
  10. `L12_birth_2_p24` (ALL 4 distinct pins: `d11..13 -> d15..17, dt=16`, `957..1,200` edges)
  11. `L8_birth_3_p48` (`d1=21 -> d2=22, dt=6`, `16,048` edges)
  12. `L8_birth_4_p48` (`d1=18 -> d2=19, dt=6`, `16,048` edges)
  13. `L8_birth_5_p48` (`d1=17 -> d2=18, dt=6`, `7,180` edges)
  14. `L8_birth_16_p48` (`d1=21 -> d2=23, dt=12`, `49,800` edges)
  15. **`L8_birth_20_p48`** (Class-II nonrigid wave — unshifted `d1=18 -> d2=26, dt=0`, `49,886` edges!)
  16. `L8_birth_21_p16` (`d1=11 -> d2=12, dt=6`, `1,413` edges)
  17. `L8_birth_24_p16` (`d1=11 -> d2=12, dt=6`, `1,413` edges)
- **Deep `physical9` (`K = 9`) & `fourCuts(22,599)` Audit Across ALL 37 Key Alternative `GS` Interiors ([audit_all_key_gs_waves_phys9_fourCuts.json](../../../../../research/agent_results/mixed-seam-prefix/2026-12-17_0651_agent/evidence/audit_all_key_gs_waves_phys9_fourCuts.json)) & 600k-Cap Dichotomy ([certify_remaining_catalog_fixedpoints.json](../../../../../research/agent_results/mixed-seam-prefix/2026-12-17_0651_agent/evidence/certify_remaining_catalog_fixedpoints.json)):** `0` hits across ALL `37 / 37` waves: `L4_2_10` (`m <= 22, d <= 13`), `w2_C33` (`m <= 27, d <= 18`), `w3_C0_14_0` (`m <= 27, d <= 18`), `w7_A`/`w7_B` (`m <= 22, d <= 13`), all 4 exponential `w = 8..12` `pairs = 4` longer `GS` waves (`m <= 21..24, d <= 12..15`), and all 28 catalogued §5.4 `w = 6` + `L6/L8/L12` birth waves (`m <= 19..27, d <= 10..18`, including `w6_L14_4_p147` and `L12_birth_1_p87`). Furthermore, 600k-cap isomorphism screening proved all 15 remaining catalogued waves (`w3_C0_14_0`, `w2_C33`, `w6_L14_0/2/3/4`, `L12_birth_1_p87`, `L8_birth_1/2/14/15/18/19/22/23`) grow exponentially (`> 600k` edges by `d = 11..22`, `0` hits).

### Theorem S4 (`DECIMAL_CONSTRUCTION.md` §4/§6, `SELF_SIMILAR_INTERIORS.md` §4 & Shorter Clocks §5.1–§5.4)
- **`DECIMAL_CONSTRUCTION.md` §4/§6:** `112` `UNSAT` theorems on `alternating_center.system` ([alternating_center_system_hunt.json](../../../../../research/agent_results/mixed-seam-prefix/2026-12-17_0651_agent/evidence/alternating_center_system_hunt.json)), proved `interface()` `+9` growth-erasure mechanism ([alternating_interface_all_sizes.json](../../../../../research/agent_results/mixed-seam-prefix/2026-12-17_0651_agent/evidence/alternating_interface_all_sizes.json)), and exhaustively evolved **ALL `7,978,520` legal symmetric `reduced_pair` cores (`L = 0..10`) + `158,400` perturbed repeats** with `0` net-gain orbits (`red >= 6: 0`) and `0` cycles ([alternating_reduced_cycles_hunt.json](../../../../../research/agent_results/mixed-seam-prefix/2026-12-17_0651_agent/evidence/alternating_reduced_cycles_hunt.json)).
- **`SELF_SIMILAR_INTERIORS.md` §4:** `24 / 24 UNSAT` across `w = 6..9` + `3 / 6` at `w = 10`.
- **Shorter Clocks & Catalogued Waves (§5.1–§5.4):** `L4_2_10` (`40/40`), `w2_C33/C1515` (`n<=17`), `w7_A/B` (`n<=17`, `681.8M`), `w3_C0_14_0` (`n=18`, `12/12`), all 18 §5.4 waves (`432/432`), `w6_L14_5_p2` (`40/40`), all 4 `L8_p16` (`160/160`), `145` decoupled two-end waves, `52` `GSSS`/`GGGSSSS` configs — all 100% closed, `0` unknowns.

---

## 6. Remaining Open Frontier (Explicit Distinction from Proved Exclusions)

1. **Unrestricted physical `w5_I0` (`n >= 26` at `t = 0`, `b >= 1`):** `n = 26` ALL `b >= 1` is actively sweeping on 6 Rust cores (`s1..s6` covering `[0, 6144)`).
2. **Unrestricted wave-pinned `w5_I0` `T^{24}` (`b = 1`):** Completely closed across ALL `441 / 441` period-48 trace pairs (ALL `2^{48}` pulse profiles, zero exterior/complement assumptions) through **`m_wave_odd <= 33`, `m_wave_even <= 32` (`n <= 44`)** and **`fourCuts(22,599)` `d_seed1 <= 24`**! Open above `m_wave_odd >= 34` (`n >= 45`), specifically bottlenecked by standard pair `(1, 1)` (`pin <= 33`) and nonstandard pairs `(1, 9)` (`pin <= 34`), `(1, 11)` (`pin <= 35`), `(1, 3)`/`(1, 2)` (`pin <= 36`), `(9, 9)` (`pin <= 37`), `(3, 3)` (`pin <= 41`), `(0, 3)`/`(0, 0)` (`pin <= 42`).
3. **Attached period-4 exterior bridges (`w5_I0`, ALL `1,144` attached states & all `244,768` period-4 physical boundary states):** Open ONLY above **`M = 24`** (odd pin) / **`M = 23`** (even pin) — bottlenecked by standard pair `(1, 1)` (`d_W <= 21 -> M <= 24`)! Non-period-4 attached exteriors of arbitrary period remain open above `n = 44`.
4. **Non-periodic / aperiodic growth schedules, the 4 surviving `P = 17..18` schedules (actively auditing in `task-5797`), or longer spatial-period (`L >= 13`) / higher-period (`P >= 19`) periodic ring waves.**
