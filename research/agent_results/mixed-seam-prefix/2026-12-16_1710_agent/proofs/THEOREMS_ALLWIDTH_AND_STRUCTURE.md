# Unconditional All-Width Impossibility & Structural Theorems for Decimal Periodic Waves

**Run directory:** `research/agent_results/mixed-seam-prefix/2026-12-16_1710_agent`\
**Date:** 2026-12-16

This note records eight rigorously verified, non-heuristic mathematical theorems established during this investigation: **seven all-width (`n >= 1`) impossibility theorems** for decimal (`base 10`) periodic interior waves and **one exact structural theorem** for the Geometry 2 alternating-center map (`research/alternating_center.py`).

---

## 1. Theorem 1 — All-Width, All-Clock, Aperiodic Impossibility for `w1_C0` (`[9, 0, 9, 18]`)

See [THEOREM_W1_ALLWIDTH.md](THEOREM_W1_ALLWIDTH.md) for the complete self-contained proof.

- **Wave:** Reset-only complementary mixed-seam wave of center width `w = 1`, `C_0 = [0]`, tile `I_0 = [9, 0, 9, 18]` (same ring orbit as `D = [1, 17, 17, 1]` from `formal/Continuum/MixedInterior.lean`).
- **Statement:** No finite physical prefix `A` of **any** length `n >= 1` can maintain perpetual mixed-seam evolution into `w1_C0` at **any** starting phase `t_0 in {0, 1, 2, 3}`, **any** clock `b >= 1`, or even **aperiodically**.
- **Proof method:** Exact `RightDP` automaton at `L = 7` collapses to `|V[7][0]| = 4`, exact converse decoupling (`good = 4`, `bad = 0`) forces every entry of `A` to match `I_0` leftward, and `17 not in {0, 9, 18}` (or infinite descent to the physical edge `A[0] = 17`) gives a contradiction.
- **Verification:** `experiments/verify_w1_allwidth_proof.py` (exact deterministic check, no SAT solver required).

---

## 2. Theorems 2–7 — All-Width (`n >= 1`) Impossibility via All-Spatial-Phase Time-Periodic Strip Rigidity

### General Soundness Reduction (All Spatial Phases + Small-`n` Base)

Let `W` be a periodic bulk wave of tile length `L` containing at least one non-`9` entry per tile, with fixed-coordinate `ring_pair` orbit `W_0, W_1, ..., W_{P-1}` of return period `P` (`P` pairs = `2P` decimal additions, `W_P = W_0`). Suppose a finite prefix `A` of length `n >= 1` (`A[0] = 17`, `f_in = 0`, `F_in = 0`, `q[0] = 8`) attached to `W^inf` returns periodically after `P` pairs (i.e. `p_t` agrees with `W_t^inf` on all sufficiently large columns `j >= m` for all `t in {0, ..., P-1}`).

Let `m >= 0` be the **minimum** column index such that `p_t[j] = W_t[j mod L]` for all `j >= m` and all `t in {0, ..., P-1}` (since `A[0] = 17` and `p_t` differs from `W_t` at the physical edge, `m >= 1`).

1. **Right boundary exactness:** Because every column `j >= m + 1` matches `W_t^inf` and each tile of `W_t` contains a non-`9` reset, the backward growth carry `b_in` and backward stay carry `H_in` entering column `m` from column `m + 1` are **uniquely determined** by `W_t^inf` and equal `(b_car[t][(m + 1) mod L], H_car[t][(m + 1) mod L])`.
2. **Case `m >= F_0` (All-spatial-phase strip rigidity):** The window of `F_0 + 1` columns `[m - F_0, ..., m]` satisfies the exact `P`-periodic strip equations with column `m` pinned to `W_t[m mod L]` and incoming right carries `(b_car[t][(m + 1) mod L], H_car[t][(m + 1) mod L])`, while by minimality of `m`, column `m - 1` must differ from `W_t[(m - 1) mod L]` at some `t in {0, ..., P-1}`. If this `QF_BV` system is **UNSAT for EVERY spatial phase `r = m mod L in {0, ..., L - 1}`**, then `m >= F_0` is **impossible**.
3. **Case `1 <= m < F_0` (Exhaustive small-`n` physical base):** The remaining finite cases `n = m in {1, ..., F_0 - 1}` across all `L` tile rotations `rot in {0, ..., L - 1}` are checked directly by the exact physical-edge `QF_BV` solver (`A[0] = 17, f_in = 0, F_in = 0, q[0] = 8`).
4. **Mandatory positive control:** Before every UNSAT check, the solver verifies `assert s.check() == z3.sat` with all free strip columns fixed to the true wave `W_t`, ruling out over-constrained encoding bugs.

### Certified Theorems Table (`experiments/audit_all_phases_rigidity.py` -> `evidence/all_phases_rigidity_audit.json`)

| # | Wave Name | Tile `W_0` | `L` | Period `P` (pairs) | Strip Width `F_0` | All `L` Spatial Phases | Small-`n` (`1..F_0-1` × all `L` rots) | Status |
|---|---|---|---:|---:|---:|---|---|---|
| **2a** | `w2_C11` | `[9, 1, 1, 9, 17, 17]` | 6 | 12 (`b = 1`, 6 frames) | 8 | 6/6 UNSAT (`2.5–11.6s`) | 42/42 UNSAT (`n=1..7 × rot=0..5`) | **PROVEN (`n >= 1`)** |
| **2b** | `w2_C11_b2` | `[9, 1, 1, 9, 17, 17]` | 6 | 24 (`b = 2`, 12 frames) | 8 | 3/3 half-period = 6/6 UNSAT (`8.7–9.9s`) | Covered `n=1..14` via Node MITM | **PROVEN (`n >= 1`)** |
| **3** | `L4_4_2` | `[4, 2, 2, 4]` | 4 | 8 (4 frames) | 8 | 4/4 UNSAT (`2.2–5.2s`) | 28/28 UNSAT (`n=1..7 × rot=0..3`) | **PROVEN (`n >= 1`)** |
| **4** | `L4_14_16` | `[14, 16, 16, 14]` | 4 | 8 (4 frames) | 8 | 4/4 UNSAT (`2.1–4.3s`) | 28/28 UNSAT (`n=1..7 × rot=0..3`) | **PROVEN (`n >= 1`)** |
| **5** | `L3_18_0` | `[18, 0, 18]` | 3 | 12 (6 frames) | 8 | 3/3 UNSAT (`5.1–6.1s`) | 21/21 UNSAT (`n=1..7 × rot=0..2`) | **PROVEN (`n >= 1`)** |
| **6** | `L5_17_3` | `[17, 3, 14, 3, 17]` | 5 | 20 (10 frames) | 6 | 5/5 UNSAT (`1.9–3.5s`) | 25/25 UNSAT (`n=1..5 × rot=0..4`) | **PROVEN (`n >= 1`)** |
| **7** | `L5_1_15` | `[1, 15, 4, 15, 1]` | 5 | 20 (10 frames) | 6 | 5/5 UNSAT (`2.2–2.9s`) | 25/25 UNSAT (`n=1..5 × rot=0..4`) | **PROVEN (`n >= 1`)** |

*(Also checked: asymmetric wave `[1, 11, 17, 7]` (`L = 4`, `P = 2`) is strip-rigid UNSAT at `free = 6`, `pin = 0` in both orientations `fwd`/`rev` at both `P = 4` (`0.17–0.29s`) and `P = 8` (`0.35–1.12s`).)*

---

## 3. Structural Dichotomy — Why Non-Rigid Waves Survive Strip Rigidity (`+9` Carry-Absorption Cones)

By inspecting the exact difference matrices `val - wave` (`experiments/inspect_plus9_defects.py` -> `evidence/plus9_defect_anatomy.json`) for the surviving non-rigid waves (`w2_C33`, `L4_2_10`, and the primary target `w5_I0` at `P = 48`):

- **Universal `+9` Carry-Absorption Gauge Invariance:** Whenever a wave column `p[j] in {1..8}` sits immediately left of `p[j+1] in {10..17}` (non-9, non-18), lifting `p[j] -> p[j] + 9` lowers `d_hi[j]` by `1` while flipping `f_out[j]: 0 -> 1`, which raises `d_lo[j+1]` by `1` without changing `f_out[j+1] = 1`. Thus `q[j+1] = d_lo[j+1] + d_hi[j]` and **every column `>= j+1`** remain 100% invariant!
- **Observed in EVERY Class II wave:**
  - `w2_C33` (`P = 12`, `pin = 0`): 10/12 slices UNSAT; ONLY `t = 5` (`6 -> 15` next to `12`) and `t = 11` (`12 -> 3` next to `6`) survive. Moving leftward, the defect opens a causal light cone (`2 -> 6 -> 10 -> 10 -> 11 -> 12` nonzero slices/column) that wraps around `mod 12` within 4 columns and produces a chaotic non-wave period-12 half-line (`SAT` through `free = 12`).
  - `L4_2_10` (`P = 8`, `pin = 0`): ONLY `t = 7` (`+9`) survives at `j_test`, opening a period-8 cone (`1 -> 2 -> 5 -> 7 -> 8` nonzero slices/col) through `free = 10`.
  - **Primary `w5_I0` (`P = 48`, `b = 1`):** Exact 2-orbit spatial shift symmetry verified across all spatial phases `pin = 0..5` (`experiments/w5_b1_all_pins.py`):
    - **Even `pin in {0, 2, 4, 6, 8, 10}`:** 34/48 slices UNSAT; 14/48 SAT (all `-8 mod 24` shifts of `[5,6,7,11,12,13,14]` + complements), including the birth-law alias `q = 14 ≡ 9 (mod 5)` at `t = 11`.
    - **Odd `pin in {1, 3, 5, 7, 9, 11}`:** **46/48 slices UNSAT** at `free = 8`; ONLY `2/48` SAT (`t = 13: 6 -> 15` next to `12`, and complement `t = 37`, shifted `-8 mod 24` across odd pins). At `free = 9`, this launches anti-periodic `+9/-9` pulses at `(t=13, col 8)`, `(t=21, col 6)`, `(t=37, col 8)`, `(t=45, col 6)` — matching the wave's translation speed (`-2 cols / 8 pairs`) while leaving completely unperturbed wave gaps at `t = 16` and `t = 40`!
- **Key strategic takeaway:** Because Class II waves (including primary `w5_I0`) genuinely admit non-wave periodic left half-lines driven by `+9` carry-absorption cones, pure one-sided local strip rigidity (ignoring the physical left boundary `A[0] = 17`) cannot close them by itself; closing `w5_I0` requires coupling both ends (MITM, physical-edge constraints, or global invariants).

---

## 4. Theorem 8 — Exact Mod-9 Outer-Shell Rigidity for Geometry 2 (`alternating_center.py`)

In `research/DECIMAL_CONSTRUCTION.md` §4 (`research/alternating_center.py`), the two-phase alternating-center map `reduced_pair(i, core)` applies `center_pair(i, core)` to a symmetric center `core` and strips whole copies of `B_{1-i}[0]` (length 20) from both ends. Because `pad_i = B_{1-i}[0..3]` is automatic, stripping `v >= 1` repeats on any symmetric `core` of length `>= 30` depends strictly on the outer 15 entries `core[0..14]` through a finite carry automaton (`(c_lo, c_hi, c2_lo, c2_hi) in {0, 1}^4`).

- **Exact Enumeration Theorem (`experiments/verify_geom2_mod9_theorem.py` -> `evidence/geom2_shell_theorem.json`):** Out of all `19^{15} = 1.518 × 10^{19}` possible 15-entry outer shells `core[0..14]`:
  - **Phase `i = 0` (`B_0[0..14] = [7,4,15,0,17,16,18,11,15,4,6,3,9,11,5]`):** Exactly **1,600** shells trigger `v >= 1` (verified independently in Node.js and Python). **0 out of 1,600** have any non-mod-9 difference from `B_0[0..14]`! Positions `11, 12, 13` are strictly locked to `[3, 9, 11]`, and every remaining position differs from `B_0[k]` only by `0` or `±9`.
  - **Phase `i = 1` (`B_1[0..14] = [12,15,9,7,13,17,3,1,13,17,11,14,3,18,1]`):** Exactly **2,560** shells trigger `v >= 1`. **0 out of 2,560** have any non-mod-9 difference from `B_1[0..14]`! Positions `1, 2, 3` are strictly locked to `[15, 9, 7]`, and every remaining position differs from `B_1[k]` only by `0` or `±9`.
- **Consequence:** Every repeat-gaining event `v >= 1` in `reduced_pair(i, core)` (for `|core| >= 30`) is necessarily a pure `±9` carry-erased lift of the exterior repeat `B_i[0..14]` itself — generalizing the single `4 -> 13` example noted in `DECIMAL_CONSTRUCTION.md` §4 to a complete exact characterization.
