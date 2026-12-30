# Handoff — Independent Gap-Review & Cut-Reachability Investigation (`2026-12-16_2117_agent`)

- **Status:** **OPEN** (no decimal Lychrel witness found; all audit items in `research/AGENT_GAP_REVIEW.md` settled; new all-width theorem, exact 4-bit zero-prelock certificates, complete `M = 0..6` 1,144-state exterior bridge exclusions, `n = 16` mod-3 `w7` sweep, seam-birth wave census, and forward/backward cut interface traces delivered).
- **Assignment:** [AGENT_GAP_REVIEW.md](../../../AGENT_GAP_REVIEW.md) (following up on the frozen prior run [2026-12-16_1710_agent/HANDOFF.md](../2026-12-16_1710_agent/HANDOFF.md), left untouched).
- **Short Proofs:** [proofs/GAP_REVIEW_PROOFS.md](proofs/GAP_REVIEW_PROOFS.md).

---

## 1. Executive Summary of Results

1. **All Gap Audits Settled (`AGENT_GAP_REVIEW.md` §1–3):**
   - **Width-1 descent (`w1_C0 = [9,0,9,18]`) all 4 phases audited:** explicitly verified odd phases `t = 1, 3` on the `82` wave-ending suffixes of `V[8]` (guaranteed along the descent from even phases `t = 0, 2` where `|V[8]| = 5` collapses unconditionally): **all 48 valid carry transitions pass strict converse decoupling** (`strict_ok = 48, strict_fail = 0`), plus `0` survivors across `n = 1..7 × t = 0..3`.
   - **Exact 4-bit pinned boundary `(f_m, F_m, b_{m+1}, H_{m+1})` on `PRIMARY w5_I0` (`P = 48`, zero prelocks, NO complement symmetry):**
     - Settled the previous run's open query `pin = 2, free = 8, t = 3`: **`UNSAT` (`4.54s`)**.
     - Even pin (`pin = 0`) collapsed from `14/48` to **`6/48` pure `±9` slices**: `{5:17, 6:1, 7:4, 29:1, 30:17, 31:14}` (killing the `q = 14` birth alias at `t = 11` and all of `t = 11..14, 35..38`). Certified by single zero-prelock disjunction queries at `free = 6` (`1.92s`) and `free = 8` (`8.90s`), with positive controls `SAT` and saved SMT-LIB2 inputs.
     - Odd pin (`pin = 1`) single zero-prelock disjunction outside `{13:15, 37:3}` certified **`UNSAT` at `free = 8` (`11.14s`)** (`free = 6` is `SAT` in `1.72s`, so `free = 8` is sharp), with saved SMT-LIB2 inputs.
   - **Audited `AGENT_GAP_REVIEW.md` §3 (`(0,14,0)` phase-1 birth -> frame-2 obstruction):** independently verified `frame1_birth = sat` (free-left `m = 5, 6`; physical `17` `m = 3..7`) and **`frame2_survive = unsat`** in every case.
   - **Audited `CARRY_ABSORPTION.md` §4 (third-frame strip obstruction):** 2-frame yields exact `C6` solutions `[(3,13,0,13,3), (7,14,17,5,7)]`; 3-frame yields uniquely `[(3,13,0,13,3)]`.

2. **Priority 1 — 48-Pair Cut Automaton Reachability, Separator Search & Surviving Interface Traces:**
   - **Forward from physical `17`:** Direct period-48 Z3 proof (`checkpoints/left3_4cycle_P48_cert.smt2`, `UNSAT` in `4.54s`) shows columns `(0, 1, 2)` must follow the exact 4-cycle `[(17,13,14),(17,5,0),(17,6,11),(17,8,17)]`, uniquely forcing `f_2 = (1,0,1,1)`, `F_2 = (1,0,0,1)`, and **`H_3 = (1,0,0,1)`** (only `b_3 ∈ {0,1}` free), and pruning `col 3` for **all periods `P = 4m`** to exact cores of `9, 9, 12, 9` values/phase (with `k = 1` strictly `<= 8`, `|C_3| = 32, 24, 31, 32` out of 160).
   - **Exact algebraic cut laws** verified `48/48`: mod-9 `Phi_9(S_j) ≡ 0`, mod-11 `A_j[t+1] ≡ (-1)^j (2u_j[t] + F_j[t] + H_{j+1}[t]) (mod 11)`, mod-2 `p_j[t+1] ≡ F_{j-1}[t] + H_{j+1}[t] (mod 2)` — none obstructs `w5_I0`.
   - **Local-window inductive separator no-go:** On the minimal 160-state/slice cut automaton `C_j(t) = (d_hi[j](t), f[j](t), b[j+1](t), F[j](t), H[j+1](t))`, `k = 1` mixes to `156/160` states in 3 steps (`576/576` wave hits) and `k = 2` mixes to `12,300/25,600` states in 5–6 steps (`96/96` wave targets hit at step `1–2`). Any symbolic inductive separator must couple `k >= 3` time slices (and wrap-around periodicity).
   - **Surviving backward interface traces (both pins, NO complement symmetry):**
     - `pin = 1`: `single_t13_only` (`t = 13 -> 15, t = 37 == wave`) is `SAT` through `free = 10` (`free = 11` `unknown` at 45s); `double_t13_t37` is `SAT` at `free = 8, 9` (`free = 10` `unknown` at 45s). Exact backward causal cone of `single_t13_only` (`free = 8`, 0 unknowns):
       - `d = 1` (`col m-1`): `1/48` `[13]`
       - `d = 2` (`col m-2`): `10/48` `[5, 6, 7, 11, 12, 13, 14, 29, 30, 31]` (`38/48 UNSAT` — exact union of local coupling `{11..14}` and even-pin `±9` pulses `{5,6,7,29,30,31}`!)
       - `d = 3` (`col m-3`): `19/48` `[3, 4, 5, 6, 7, 10, 11, 12, 13, 16, 21, 27, 28, 29, 30, 31, 37, 40, 45]` (`29/48 UNSAT`)
     - `pin = 0`: out of all 7 non-empty subsets of `{5, 6, 7}` (locking `{29, 30, 31}` to wave, `free = 8`): `[6]`, `[7]`, `[5,6,7]` are **`UNSAT`** (`1.23–2.05s`); `[5]`, `[5,6]`, `[5,7]`, `[6,7]` are **`SAT`** (`free = 9, 10` `unknown` at 35–45s). Exact backward causal cones (`free = 8`, 0 unknowns):
       - `active = [5]`: `d = 2`: `8/48` `[4, 5, 13, 16, 21, 37, 40, 45]`; `d = 3`: `23/48` `[3, 4, 5, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46]`.
       - `active = [5, 7]`: `d = 2`: `10/48` `[3, 4, 5, 6, 13, 16, 21, 37, 40, 45]`; `d = 3`: `26/48` `[2, 3, 4, 5, 6, 7, 12..17, 19..22, 36..41, 43..46]`.
   - **Direct 48-pair physical reachability `S_{-1} ->* S_m`:** `n = 10` (`pin = 1, 0`): `8/8 UNSAT` (`31–40s`); `n = 18` (`pin = 1, 0`): `8/8 unknown` (25s timeout).

3. **Priority 2 — All 1,144 Physically-Attached `GSGSGSGS` Exterior States + `w7_A`/`w7_B` `n = 16` Mod-3 Sweep:**
   - Verified physical attachment to `p_0 = 17` (forward & reverse carries + real 8-step decimal reverse-and-add replay on representative attached prefixes of each SCC) for **all 1,144** cut states (`20` SCC 0 + `20` SCC 1 + `1,104` SCC 2; `1,058` distinct 16-bit carry tuples packed into 32 bits).
   - **Simultaneous zero-prelock bridge exclusions across ALL 1,144 exterior states × ALL wave phases × ALL 4-pair time shifts:**
     - **`PRIMARY w5_I0` (`P = 48`):** **`M = 0..6` ALL `48/48 UNSAT` + `M = 0` (`0` hits), ZERO unknowns!** (`M = 7`: `3/8 UNSAT, 5/8 unknown` at 45s).
     - **`w2_C33` (`P = 12`):** **`M = 0..5` ALL `40/40 UNSAT` + `M = 0`, ZERO unknowns!**
     - **`L4_2_10` (`P = 8`):** **`M = 0..4` ALL `32/32 UNSAT` + `M = 0`, ZERO unknowns** (`M = 5`: `5/8 UNSAT, 3/8 unknown`).
     - **`w7_A` (`P = 32`):** **`M = 0..3` ALL `24/24 UNSAT` + `M = 0`, ZERO unknowns!**
   - **Exhaustive `w7_A` & `w7_B` `n = 15, 16` MITM with explicit `mod 3` tracking (`AGENT_GAP_REVIEW.md` §1):**
     - **107,507,938** total LeftCore×RightDP candidates (`35,874,521` mod-3 valid for `3 ∤ b`) across `(w7_A, w7_B) × (t0 = 0, 1) × (n = 15, 16)`: **0 hits** and **0 prefixes reaching frame 16** (`ge16_all = 0`, excluding returns at any period `16b`, `b >= 1`, under the `LeftCore` periodicity filter).
     - Explicitly confirms the `w7_A t0 = 1 n = 15` `maxF = 14` near miss fails the `mod 3` test (`reqMod3 = 1`): among mod-3-valid prefixes, `maxF` drops from `14` to `10` (and across all `n = 15, 16`, `maxF_mod3 <= 12`).

4. **Priority 3 — New Seam-Birth Waves, Brand-New Class-I All-Width Theorem (`L12_9wave_P24`) & Universal Free-Wave Coupled Search:**
   - **Exhaustive ring classification (`L = 6, 8, 12 (w=5 anti), 14 (w=6 anti)`, 0 unknowns)** discovered genuine seam-birth (`q ∈ {4, 14} -> 9`) periodic waves:
     - **`L12_9wave_P24` (`[9,5,14,12,12,15, 9,13,4,6,6,3]`, `L = 12, P = 24`):** **BRAND-NEW CLASS-I ALL-WIDTH IMPOSSIBILITY THEOREM!** All `12/12` spatial pins certified zero-prelock 4-bit rigid (`ctrl = sat, dev = unsat`), algebraic zero-padding proof verified, and `84/84` direct physical `n = 1..7` checks `UNSAT` (0 unknowns).
     - **`L12_birth_P24` (`[8,10,10,14,5,13, 10,8,8,4,13,5]`, `L = 12, P = 24`, genuine seam-birth wave):** Class II on even pins; excluded against all 1,144 exterior states at `M = 0..3` (`48/48 UNSAT`, 0 unknowns) AND direct physical `n = 3..9` (`84/84 UNSAT`, 0 unknowns).
     - **`L8_birth_P48_s72` (`[9,16,12,16, 9,2,6,2]`, `L = 8, P = 48`, genuine seam-birth wave):** Class II; excluded against all 1,144 exterior states at `M = 0..3` (`24/24 UNSAT`, 0 unknowns).
     - Also catalogued 25 birth waves in `L8_sym`, 3 in `L12_anti_w5`, and 6 new `w = 6` (`L = 14`) waves in `evidence/birth_waves_L6_14.json`.
   - **Universal FREE-WAVE coupled physical witness search** (`A + C + A^rev -> A + T + C + T^rev + A^rev`, `k = 0, 1` simultaneously, arbitrary center `C`, arbitrary tile `T`, NO fixed wave/seams, physical `p_0 = 17` every pair):
     - `P = 4` (`|T| = 2`): `w = 1..4, n = 3..8` ALL `24/24 UNSAT`; `w = 5, n = 3..4` `UNSAT` (`n = 5` `unknown`).
     - `P = 6` (`|T| = 3`): `w = 1..5, n = 3..8` ALL **`30/30 UNSAT`** (0 unknowns).
     - `P = 8` (`|T| = 4`): `w = 1..2, n = 3..5` `UNSAT` (`n = 6` `unknown`); `w = 3..4, n = 3..4` `UNSAT` (`n = 5` `unknown`); `w = 5, n = 3` `unknown`.
     - `P = 10` (`|T| = 5`): `w = 1..4, n = 3..6` ALL **`16/16 UNSAT`** (0 unknowns).
     - `P = 12` (`|T| = 6`): `w = 1..2, n = 3..4` `UNSAT` (`n = 5` `unknown`); `w = 3..4, n = 3` `UNSAT` (`n = 4` `unknown`).

---

## 2. Complete Table of Retained `unknown` / Timed-Out Queries

Every solver timeout is explicitly retained (never treated as an exclusion):

| Experiment / File | Query | Timeout | Status |
|---|---|---:|---|
| `evidence/priority1_cut_reachability.json` | `pin = 1, single_t13_only, free = 11` | 45s | `unknown` |
| `evidence/priority1_cut_reachability.json` | `pin = 1, double_t13_t37, free = 10` | 45s | `unknown` |
| `evidence/priority1_cut_reachability.json` | `pin = 0, any_in_567, free = 9, 10` | 45s | `2/2 unknown` |
| `evidence/priority1_cut_reachability.json` | Direct physical `PRIMARY w5_I0`, `n = 18` (`pin = 1, 0`, 4 phases each) | 25s | `8/8 unknown` |
| `evidence/new_birth_waves_and_solitons.json` | `pin = 0` solitons `[5, 7]` and `[6, 7]` at `free = 10` | 35s | `2/2 unknown` |
| `evidence/priority2_1104_intersect.json` | All 1,144 exterior -> `L4_2_10` (`P = 8`), `M = 5` | 30s | `3/8 unknown` (`5/8 UNSAT`) |
| `evidence/priority2_deep_w5_and_cone.json` | All 1,144 exterior -> `PRIMARY w5_I0` (`P = 48`), `M = 7` | 45s | `5/8 unknown` (`3/8 UNSAT`) |
| `evidence/priority3_free_wave_witnesses.json` | Free-wave `P = 4 (w=5, n=5)`, `P = 8 (w=1..2 n=6; w=3..4 n=5; w=5 n=3)` | 12–15s | `6 unknown` |
| `evidence/priority1_separator_and_traces.json` | Free-wave `P = 12 (w=1..2 n=5; w=3..4 n=4)` | 15s | `4 unknown` |

*(Note: `M = 6, wo = 0, t_sh = 1` on `PRIMARY w5_I0` was `unknown` at 45s in `priority2_deep_w5_and_cone.json` and subsequently settled as `UNSAT` in `27.91s` in `evidence/m6_and_L12_9wave_cert.json` + `checkpoints/bridge_1144_w5_M6_wo0_tsh1.smt2`.)*

---

## 3. Saved SMT-LIB2 Certificates (`checkpoints/`)

All files below can be checked directly with `z3 <file>` (every one was paired with a verified `SAT` positive control before writing):

- `checkpoints/left3_4cycle_P48_cert.smt2` (`UNSAT`, `4.54s`): exact period-48 physical cols `(0, 1, 2)` 4-cycle lock.
- `checkpoints/w5_pin1_4bit_zero_prelock_free6.smt2` (`SAT`, `1.72s`) & `checkpoints/w5_pin1_4bit_zero_prelock_free8.smt2` (`UNSAT`, `11.14s`): exact 4-bit odd-pin zero-prelock disjunction on `PRIMARY w5_I0`.
- `checkpoints/w5_pin0_4bit_zero_prelock_free6.smt2` (`UNSAT`, `1.92s`) & `checkpoints/w5_pin0_4bit_zero_prelock_free8.smt2` (`UNSAT`, `8.90s`): exact 4-bit even-pin zero-prelock disjunction on `PRIMARY w5_I0`.
- `checkpoints/L12_9wave_P24_pin0_free8.smt2` (`UNSAT`, `4.16s`) & `checkpoints/L12_9wave_P24_pin1_free6.smt2` (`UNSAT`, `1.06s`): exact 4-bit rigidity certificates for the new Class-I all-width wave `L12_9wave_P24`.
- `checkpoints/bridge_1144_w5_M4_wo0_tsh0.smt2` (`UNSAT`, `6.78s`) & `checkpoints/bridge_1144_w5_M6_wo0_tsh1.smt2` (`UNSAT`, `27.91s`): simultaneous all-1,144 physically-attached exterior states -> `PRIMARY w5_I0` bridge exclusions.

---

## 4. Exact Reproduction Commands

Run from the repository root (`.`):

```powershell
# 0. Baseline gap-review checks
python -B -m research.check_agent_gaps
python -B -m research.check_agent_gaps --pin

# 1. Gap audits (w1_C0 all 4 phases, pin=2 t=3, exact 4-bit pin=0, §3 birth & §4 third-frame)
python -B research\agent_results\mixed-seam-prefix\2026-12-16_2117_agent\experiments\audit_gaps_and_pin0_4bit.py
python -B research\agent_results\mixed-seam-prefix\2026-12-16_2117_agent\experiments\audit_absorption_and_birth.py

# 2. Priority 1 (48-pair cut reachability, causal cones, forward S_2/S_3 anatomy, k=1,2 separator no-go)
python -B research\agent_results\mixed-seam-prefix\2026-12-16_2117_agent\experiments\priority1_cut_reachability.py
python -B research\agent_results\mixed-seam-prefix\2026-12-16_2117_agent\experiments\priority1_separator_and_traces.py

# 3. Priority 2 (All 1,144 attached exterior states -> w5_I0 M=0..7, w2_C33, L4_2_10, w7_A; w7 n=15..16 mod-3 MITM)
python -B research\agent_results\mixed-seam-prefix\2026-12-16_2117_agent\experiments\priority2_1104_intersect.py
python -B research\agent_results\mixed-seam-prefix\2026-12-16_2117_agent\experiments\priority2_deep_w5_and_cut_cone.py
python -B research\agent_results\mixed-seam-prefix\2026-12-16_2117_agent\experiments\close_m6_and_certify_smt2.py
node --max-old-space-size=4096 research\agent_results\mixed-seam-prefix\2026-12-16_2117_agent\experiments\mitm_w7_n16_mod3.cjs

# 4. Priority 3 (Seam-birth ring census, L12/L8 birth wave tests, universal free-wave coupled search)
node research\agent_results\mixed-seam-prefix\2026-12-16_2117_agent\experiments\classify_birth_waves_L6_12.cjs
python -B research\agent_results\mixed-seam-prefix\2026-12-16_2117_agent\experiments\test_new_birth_waves_L12.py
python -B research\agent_results\mixed-seam-prefix\2026-12-16_2117_agent\experiments\priority3_coupled_departures.py
```

---

## 5. Open Frontier & Best Next Moves

1. **Exact 48-pair cut-space reachability (`S_2^* ->* w5_I0`):** Since `k = 1, 2` local window abstractions mix completely and `M = 0..6` from all 1,144 4-periodic exteriors is `UNSAT`, the two sharpest next attacks are:
   - **SAT/PDR/IC3 model checking on the 48-pair spatial transition relation `S_j -> S_{j+1}`** (e.g., bit-level PDR/IC3 on the 48×8 = 384-bit cut vector `C_j`, where `S_2^*` has only 48 free bits `b_3[0..47]` and the target is the exact pinned wave cut) — this directly synthesizes a `k >= 3` / global inductive separator or returns a concrete finite-width witness at arbitrary `n >= 18`!
   - **Bounded-defect backward search from `pin = 1` / `pin = 0`** using the newly mapped causal cones (`1 -> 10 -> 19` and `1 -> 8 -> 23`) to push direct physical reachability beyond `n = 18` and 1,144-state exterior bridges beyond `M = 7`.
2. **Non-`GS` / longer-clock exteriors and `w = 6` (`L = 14`) / `P >= 12` free-wave coupled searches:** Our census catalogued 6 brand-new `w = 6` (`L = 14`) waves and 25 `L8_sym` seam-birth waves in `evidence/birth_waves_L6_14.json`; testing their 4-bit rigidity and 1,144-state exterior bridges is immediate.
