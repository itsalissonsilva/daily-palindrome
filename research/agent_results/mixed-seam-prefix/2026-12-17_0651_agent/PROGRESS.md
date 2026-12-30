# Live Progress Log — Exhaustive Search for a Decimal Lychrel Witness

**Run path:** `.\research\agent_results\mixed-seam-prefix\2026-12-17_0651_agent`\
**Last Updated:** 2026-12-18 18:35 São Paulo\
**Status:** **ACTIVE (OPEN — NO VERIFIED WITNESS YET)**

---

## 1. Major Verified Breakthroughs & Coverage (`EXHAUSTIVE_PREFIX_AGENT_BRIEF.md`)

### A. 25% — **COMPLETE CERTIFIED CLOSURE OF UNRESTRICTED `n = 23`, `n = 24`, AND `n = 25` ACROSS EVERY POSITIVE CLOCK `b = 1, 2, ..., ∞`!! (`4.906 BILLION` DISTINCT REPLAYS, `63.364 BILLION` GROUPED ENTRIES PRUNED!)**
- **`n = 23` ALL `b >= 1` (`evidence/unrestricted_n23_all_b_summary.json`):** `8,193 / 8,193` endings (`129` chunks, `0` gaps), **`274,212,652` distinct replays (`2.746B` pruned), `maxF = 12`, `0` hits!**
- **`n = 24` ALL `b >= 1` (`evidence/unrestricted_n24_all_b_summary.json`):** `8,193 / 8,193` endings (`257` chunks, `0` gaps), **`977,365,239` distinct replays (`12.143B` pruned), `maxF = 13`, `0` hits!**
- **`n = 25` ALL `b >= 1` — JUST 100% CLOSED & CERTIFIED (`evidence/unrestricted_n25_all_b_summary.json`):**
  - `8,193 / 8,193` endings (`513` disjoint chunks `[0..8193)`, `0` gaps), **`3,654,287,322` (3.654 BILLION!!) distinct replays (`48.475 BILLION` pruned), `maxF = 15` (`2` passed `f15`, `0` passed `f16..f24`), `0` hits (`12.34h` CPU)!**
  - **Phase-Shift Transfer Corollary (ALL `b >= 1`):** Raises unrestricted minimum length across all 8 phases: **`t = 0 -> n >= 26` (directly meets our `n = 26..33` structured frontier with ZERO gap!)**, `t = 7 -> n >= 25`, `t = 6 -> n >= 24`, `t = 5 -> n >= 23`, `t = 4 -> n >= 22`, `t = 3 -> n >= 21`, `t = 2 -> n >= 20`, `t = 1 -> n >= 19`!
- **`n = 26` ALL `b >= 1` — `s2` 100% DONE, `s7` LAUNCHED, `608 / 1024` (`59.4%`) COMPLETED (`0` hits, `maxF = 15`):**
  - `s2 [1024, 2048)`: **100% DONE (`128 / 128`, exit code 0, `maxF = 15`, `0` hits!)**
  - `s1 [0, 1024)`: **`118 / 128` (`92.2%`)** (`s8` launches immediately upon `s1` exit!)
  - `s3 [2048, 3072)`: `103 / 128` (`80.5%`), `s5 [4096, 5120)`: `96 / 128` (`75.0%`), `s4 [3072, 4096)`: `82 / 128` (`64.1%`), `s6 [5120, 6144)`: `81 / 128` (`63.3%`), `s7 [6144, 7168)`: active (`task-5987`).

### B. 40% — Arbitrary-Width `w5_I0` (`320 / 332` Dead Forever + Low-RAM CSR `physical9` & `fourCuts(22,599)` MITM on Final 7 Pairs!)
- **All-Widths Extinction (`320 / 332` = `96.4%` of all nonstandard 48-pair `w5_I0` histories DEAD across ALL widths `n = 1..∞`, `0` hits):** `24` of the final `31` pairs (`46` ordered histories) permanently killed to `0` edges; early & late pulses completely separated; only `7` pairs (`12` ordered histories) remain open: `(1,9), (1,11), (1,3), (1,2), (3,3), (9,9), (0,3)`.
- **NEW — Low-RAM CSR `B_d x physical9/physical10` + `fourCuts(22,599)` MITM (`evidence/mitm_closed_clock_final7_phys9.jsonl`, `evidence/mitm_closed_clock_0_1_and_1_9_d23.jsonl`, `evidence/mitm_closed_clock_phys10.jsonl`, bit-for-bit verified against `research/closed_clock.cjs`):**
  - `(1, 9)`: **`pin <= 36` CLOSED (`K = 10`)**, `fourCuts(22,599)` `d <= 23` (`M <= 26`) CLOSED (`0` hits)
  - `(1, 11)`: **`pin <= 36` CLOSED (`K = 10`)**, `fourCuts(22,599)` `d <= 23` (`M <= 26`) CLOSED (`0` hits)
  - `(1, 3)`: **`pin <= 36` CLOSED**, `fourCuts(22,599)` `d <= 24` (`M <= 27`) CLOSED (`0` hits)
  - `(1, 2)`: **`pin <= 36` CLOSED**, `fourCuts(22,599)` `d <= 24` (`M <= 27`) CLOSED (`0` hits)
  - **`(3, 3)`: `pin <= 41` CLOSED**, `fourCuts(22,599)` `d <= 29` (`M <= 32`) CLOSED (`0` hits)
  - **`(9, 9)`: `pin <= 37` CLOSED**, `fourCuts(22,599)` `d <= 25` (`M <= 28`) CLOSED (`0` hits)
  - **`(0, 3)`: `pin <= 42` CLOSED**, `fourCuts(22,599)` `d <= 30` (`M <= 33`) CLOSED (`0` hits) — **ALL `7 / 7` NONSTANDARD PAIRS CLOSED AT LEAST THROUGH `pin <= 36` (`n <= 47`) & `M <= 26`!**
  - **NEW — COMPLETELY UNRESTRICTED ALL-441-PAIRS WAVE-PINNED `w5_I0` THEOREM (`task-5495` + `task-5522` + `task-5867` + `task-5884` + `task-5922` COMPLETE!):**
    - Unrestricted `seed(1)` (`d = 18..22`, `7.92M` edges) closed `m_wave_odd <= 31`, `m_wave_even <= 30`, `fourCuts(22,599)` `d <= 22` (`0` hits; `evidence/unrestricted_wave_pinned_phys9.json`).
    - All `3 / 3` standard `group = 0` pairs closed (`evidence/mitm_closed_clock_group0_phys9.jsonl`, `evidence/mitm_closed_clock_1_1_d22.jsonl`, `evidence/mitm_closed_clock_0_1_and_1_9_d23.jsonl`, `evidence/mitm_closed_clock_phys10.jsonl`): `(0, 0)` `pin <= 42, M <= 33`; **`(0, 1)` `pin <= 36 (K = 10), M <= 26`**; **`(1, 1)` `pin <= 35 (K = 10), M <= 25`** (`0` hits!).
    - **Combined ALL-441-PAIRS Theorem:** ZERO wave-pinned `w5_I0` `T^{24}` (`b = 1`) physical witnesses exist for **`m_wave_odd <= 35` or `m_wave_even <= 34` (`n <= 46` CLOSED ACROSS ALL `2^{48}` PULSE PROFILES, ZERO EXTERIOR/COMPLEMENT ASSUMPTIONS!)**, and ZERO bridges to ANY of the `22,599` arbitrary-width period-4 physical exteriors (`244,768` expanded 8-step boundary states, including ALL `1,144` attached exterior states!) exist at **`M <= 25` (odd pin; `M <= 26` nonstandard) / `M <= 24` (even pin)** (`0` hits)!
  - **Unconditional Nonstandard Corollary:** ZERO nonstandard 48-pair `w5_I0` witnesses exist across **ALL `332 / 332` nonstandard histories** for **`pin <= 36` (`n <= 47`, `+5` widths beyond `closed_clock.cjs`!)** or for ANY of the `1,144` attached exterior states / `244,768` period-4 physical boundary states at **`M <= 26` (odd pin) / `M <= 25` (even pin)**!
  - **NEW — THEOREM D4 (`1,144 / 1,144` ATTACHED EXTERIOR STATES MACHINE-VERIFIED SUBSET OF `fourCuts(22,599)` -> `M = 0..25` CLOSED WITH ZERO PULSE ASSUMPTIONS!!):** Machine verification (`evidence/verify_1144_subset_fourCuts.json`) proved `1,144 / 1,144` (`0` missing) exact subset inclusion of BOTH `20`-cycles (`40` states) AND the entire `1,104`-state SCC inside `fourCuts()` (`22,599` cuts = `244,768` expanded 8-step boundary states), unconditionally closing ALL `1,144` attached exterior states (and all `244,768` period-4 physical boundary states!) into `w5_I0` through **`M = 0..25` (odd pin `wo = 1`) and `M = 0..24` (even pin `wo = 0`) across ALL `2^{48}` pulse profiles (`0` hits)** — MORE THAN DOUBLING the prior Z3 frontier (`M = 11..12`)!
- **All prior `w5_I0` Z3/bridge/universal proofs preserved:** Both `20`-cycles (`M = 0..12` FULL), all `1,144` attached states (`M = 0..10` Z3 + `M = 0..25` CSR!), `452+` zero-exterior structured `UNSAT` (`n = 26..33`), Universal Seam-Depth Theorem (`m_wave_odd >= 35`, `n >= 46`), Theorem B2 (`A[-1] = 7`).

### C. 20% — **EXHAUSTIVE BASE-10 GROWTH SCHEDULE CLASSIFICATION (`P = 1..18`, `31,042` NECKLACES), 100% (`3,480/3,480`) `P = 1..18` PERIODIC RING CENSUS, 17 EXPLICIT FIXED-POINT BIJECTIONS & `DECIMAL_CONSTRUCTION` §4/§6**
- **COMPLETE BASE-10 GROWTH SCHEDULE CLASSIFICATION (`P = 1..18`, `K = 1..9`, `evidence/classify_schedules_P1_18.json`):** Across ALL `31,042` primitive binary necklaces (`604` outer cycles), **EXACTLY `21`** survive `K = 8`, dropping to **EXACTLY `20`** at `K = 9` (`GSGSSSGSSSGSSGSS` **KILLED at `K = 9`** — impossible across ALL interiors & widths!; `P = 1, 3, 5, 6, 8, 10` have `0` survivors!): `GS`, `GSSS`, `GGGSSSS`, `GSGSGSS`, `GGSSSGSSS`, `GSGSGSGSS`, `GGGSSSGSSGS`, `GGGSSSGSSSS`, `GGSSSGSSGSSS`, `GGSSSGSSSGSSS`, `GSGSSSGSSSGSS`, `GSGSGSGSGSSGSS`, `GSGSGSGSGSGSGSS`, `GGGSSSGGSSSGSSSS`, `GGGSSSGSSGGGSSSS`, `GSGSGSGSGSGSSGSS`, **`GGGSSSSGSGSGSSGSS` (`7/17`)**, **`GGSSSGSSSGSSSGSSS` (`5/17`)**, **`GGGSSSGSSSSGGGSSSS` (`7/18`)**, **`GSGSGSGSGSGSGSSGSS` (`8/18`)**.
- **MASSIVE `3,480`-WAVE PERIODIC RING CENSUS ACROSS ALL `20 / 20` SURVIVING `P = 1..18` SCHEDULES (`100.0%` — ALL `3,480 / 3,480` WAVES AUDITED, ZERO SKIPPED, `0` EXACT PERIODIC EXTERIOR BRIDGES!):**
  - **`P <= 8` (`100.0%` — `735 / 735` audited, `0` hits!):** `GS` (`283 / 283`), `GSSS` (`202 / 202`), `GGGSSSS` (`131 / 131`), `GSGSGSS` (`119 / 119`).
  - **`P = 9..12` (`100.0%` — `1,113 / 1,113` audited, `0` hits!):** `GGSSSGSSS` (`256/256`), `GSGSGSGSS` (`262/262`), `GGGSSSGSSGS` (`110/110`), `GGGSSSGSSSS` (`147/147`), `GGSSSGSSGSSS` (`338/338`).
  - **`P = 13..14` (`100.0%` — `434 / 434` audited, `0` hits!):** `GGSSSGSSSGSSS` (`156/156`), `GSGSSSGSSSGSS` (`130/130`), `GSGSGSGSGSSGSS` (`148/148`).
  - **`P = 15..16` (`100.0%` — `555 / 555` audited, `0` hits!; `GSGSSSGSSSGSSGSS` KILLED at `K = 9`!):** `GSGSGSGSGSGSGSS` (`168/168`), `GGGSSSGGSSSGSSSS` (`169/169`), `GGGSSSGSSGGGSSSS` (`106/106`), `GSGSGSGSGSGSSGSS` (`112/112`).
  - **`P = 17..18` (`100.0%` — `643 / 643` audited, `0` hits!):** `GGGSSSSGSGSGSSGSS` (`79/79`), `GGSSSGSSSGSSSGSSS` (`113/113`), `GGGSSSGSSSSGGGSSSS` (`199/199`), `GSGSGSGSGSGSGSSGSS` (`252/252`) (`evidence/exhaustive_P17_18_waves_and_audit.json`).
- **17 EXPLICIT-BIJECTION ALL-WIDTHS (`n = 1..∞`) FIXED-POINT PROOFS + 600K-CAP EXPONENTIAL SEPARATION + DEEP `physical9` & `fourCuts(22,599)` AUDIT OF ALL 37 KEY ALTERNATIVE `GS` INTERIORS (`0` HITS!):**
  - Proved ALL-WIDTHS (`n = 1..∞`) non-existence via explicit verified graph-isomorphism bijections for **17 waves**: `w10_L22_pairs2_idx1`, `w11_L24_pairs2_idx2`, `w12_L26_pairs2_idx4`, `GS_census_W224`, `GS_census_W225`, `GS_census_W229`, `GGGSSSS_W108`, **`w6_L14_1_p56`**, **`L12_birth_0_p54`**, **`L12_birth_2_p24`**, **`L8_birth_3_p48`**, **`L8_birth_4_p48`**, **`L8_birth_5_p48`**, **`L8_birth_16_p48`**, **`L8_birth_20_p48`** (Class-II nonrigid!), **`L8_birth_21_p16`**, **`L8_birth_24_p16`** (`evidence/certify_catalog_fixedpoints_bijections_v2.json`).
  - 600k-cap isomorphism screening (`evidence/certify_remaining_catalog_fixedpoints.json`) separated all `15` remaining catalogued waves (`w3_C0_14_0`, `w2_C33`, `w6_L14_0/2/3/4`, `L12_birth_1_p87`, `L8_birth_1/2/14/15/18/19/22/23`) as genuinely exponentially growing (`> 600k` edges, `0` hits).
  - Audited ALL **37 / 37** key alternative `GS` interiors against **`physical9` (`K = 9`)** AND **ALL `22,599` arbitrary-width period-4 exteriors (`fourCuts()`)** with **`0` hits** (`evidence/audit_all_key_gs_waves_phys9_fourCuts.json`).
- **`DECIMAL_CONSTRUCTION.md` §4/§6 (`112` `UNSAT` + `interface()` `+9` erasure proof + ALL `7,978,520` `reduced_pair` cores `L = 0..10` + `158,400` perturbed repeats: `0` net-gain orbits, `0` cycles), `SELF_SIMILAR_INTERIORS` §4 (`24/24 UNSAT` `w=6..9` + `3/6` `w=10`), and ALL §5.1–§5.4 shorter clocks (`0` unknowns) — ALL COMPLETE!**

### D. 15% — **100% COMPLETE!! ALL `8 / 8` PHASES OF `n <= 18` ACROSS ALL `b >= 1` + §6 CODE-EQUALITY (`6,161,036,452` EXACT PAIRS AT `n = 18`, `maxF = 17`, `0` HITS!)**
