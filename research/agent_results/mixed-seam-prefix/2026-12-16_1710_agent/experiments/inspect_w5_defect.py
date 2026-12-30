"""Inspect the exact 48-pair SAT defect at t0 = 5 (and t0 = 6,7,11,12,13,14) on w5_I0!
Check:
  1. In the SAT model at free=7, t0=5: what is the FULL 48-pair diff table `rows[t][j] - wave[t][j]`
     across all columns j = 0..7 and all times t = 0..47?!
  2. Specifically: at t0 = 5, 6, 7, 11, 12, 13, 14, is `rows[t0][j_test] % 9 != wave[t0][j_test] % 9`
     ALREADY UNSAT?! Or can it differ mod 9 too?!
  3. Can we test ONLY the 7 non-redundant SAT slices [5, 6, 7, 11, 12, 13, 14] at free = 8, 9, 10, 11, 12
     AFTER fixing the 34 already-proven UNSAT slices to equal the wave (100% sound consequence!)?!
  4. ALSO: check the EXACT SAME question with `j_pin_mod = 1, 2, 3, 4, 5` — maybe ANOTHER spatial
     phase of I_0 has 0 SAT slices (48/48 UNSAT!) ALREADY at free = 5 or 6!!
"""
import json
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT / ".tmp" / "lyc48solver"))
sys.path.insert(0, str(ROOT))

import z3 as z
from research.mixed_seam import C0 as W5_C0
from research.self_similar_interior import complement
from strip_rigidity_turbo import ring_history_and_right_carries

EV = Path(__file__).resolve().parent.parent / "evidence"


def build_w5_strip(free_cols, j_pin_mod=0, timeout_ms=25000):
    I0 = [9] + list(W5_C0) + [9] + complement(W5_C0)
    P = 48
    L = 12
    hist, b_car, H_car = ring_history_and_right_carries(I0, P)
    W_cols = free_cols + 1
    j_test = free_cols - 1
    col_mod = [(j_pin_mod - (free_cols - j)) % L for j in range(W_cols)]
    right_nbr_mod = (j_pin_mod + 1) % L

    W = 5
    BV0, BV1, BV9, BV10, BV18 = [z.BitVecVal(v, W) for v in (0, 1, 9, 10, 18)]
    s = z.SolverFor("QF_BV")
    s.set(timeout=timeout_ms)

    def var_sum(k):
        x = z.BitVec(k, W)
        s.add(z.ULE(x, BV18))
        return x

    def var_dig(k):
        x = z.BitVec(k, W)
        s.add(z.ULE(x, BV9))
        return x

    def emit(row, lo_bool):
        c = lo_bool
        digits, carries = [], []
        for y in row:
            sv = y + z.If(c, BV1, BV0)
            f = z.UGE(sv, BV10)
            d = z.If(f, sv - BV10, sv)
            digits.append(d)
            carries.append(f)
            c = f
        return digits, carries

    def emit_rev(row, hi_bool):
        d_r, c_r = emit(row[::-1], hi_bool)
        return d_r[::-1], c_r[::-1]

    rows = []
    for t in range(P):
        r = [var_sum(f"p_{t}_{j}") for j in range(free_cols)]
        r.append(z.BitVecVal(hist[t][j_pin_mod], W))
        rows.append(r)

    for t in range(P):
        p = rows[t]
        p_nxt = rows[(t + 1) % P]
        d_lo, _ = emit(p, z.Bool(f"fin_{t}"))
        d_hi, _ = emit_rev(p, z.BoolVal(bool(b_car[t][right_nbr_mod])))
        pen = var_dig(f"pen_{t}")
        q_raw = [d_lo[0] + pen] + [d_lo[j] + d_hi[j - 1] for j in range(1, W_cols)]
        q = [var_sum(f"q_{t}_{j}") for j in range(W_cols)]
        for j in range(W_cols):
            s.add(q[j] == q_raw[j])
        g, _ = emit(q, z.Bool(f"Fin_{t}"))
        h_d, _ = emit_rev(q, z.BoolVal(bool(H_car[t][right_nbr_mod])))
        for j in range(W_cols):
            s.add(g[j] + h_d[j] == p_nxt[j])

    return s, rows, hist, col_mod, j_test


def inspect_t0_5():
    print("=== 1. Inspecting SAT defect model at free=7, pin=0, t0=5 ===", flush=True)
    s, rows, hist, col_mod, j_test = build_w5_strip(7, j_pin_mod=0, timeout_ms=20000)
    jm = col_mod[j_test]
    # Check what values rows[5][j_test] can take!
    allowed = []
    for val in range(19):
        if val == hist[5][jm]:
            continue
        s.push()
        s.add(rows[5][j_test] == z.BitVecVal(val, 5))
        if s.check() == z.sat:
            allowed.append(val)
        s.pop()
    print(f"At t0=5 (wave={hist[5][jm]}): allowed non-wave values of rows[5][j_test] = {allowed}", flush=True)

    # Check ALL 7 SAT t0s: what non-wave values can rows[t0][j_test] take?!
    for t0 in [5, 6, 7, 11, 12, 13, 14]:
        wv = hist[t0][jm]
        vals = []
        for val in range(19):
            if val == wv:
                continue
            s.push()
            s.add(rows[t0][j_test] == z.BitVecVal(val, 5))
            if s.check() == z.sat:
                vals.append(val)
            s.pop()
        print(f"  t0={t0:2d}: wave={wv:2d}, wave[pin]={hist[t0][0]:2d}, allowed_alt={vals}", flush=True)

    # Print full diff pattern for t0=5!
    s.push()
    s.add(rows[5][j_test] != z.BitVecVal(hist[5][jm], 5))
    assert s.check() == z.sat
    m = s.model()
    print("\nDiffs (val - wave) across t=0..23 for cols 0..6 (j_test=6, pin=7):", flush=True)
    for t in range(24):
        diffs = [m.eval(rows[t][j]).as_long() - hist[t][col_mod[j]] for j in range(7)]
        if any(d != 0 for d in diffs):
            print(f"  t={t:2d}: diffs={diffs}  (wave_test={hist[t][jm]:2d}, wave_pin={hist[t][0]:2d})", flush=True)
    s.pop()


def test_all_6_spatial_phases():
    """Check if ANY of the 6 spatial phases j_pin_mod in 0..5 has FEWER SAT slices at free=5!"""
    print("\n=== 2. Checking ALL 6 spatial phases j_pin_mod = 0..5 at free=5 (t0 = 0..23) ===", flush=True)
    for jp in range(6):
        s, rows, hist, col_mod, j_test = build_w5_strip(5, j_pin_mod=jp, timeout_ms=15000)
        jm = col_mod[j_test]
        t_start = time.time()
        uns = sat = unk = 0
        sat_t = []
        for t0 in range(24):
            s.push()
            s.add(rows[t0][j_test] != z.BitVecVal(hist[t0][jm], 5))
            st = s.check()
            if st == z.unsat:
                uns += 1
            elif st == z.sat:
                sat += 1
                sat_t.append(t0)
            else:
                unk += 1
            s.pop()
            if st == z.unsat:
                s.add(rows[t0][j_test] == z.BitVecVal(hist[t0][jm], 5))
        print(f"  pin={jp} (tested col mod12={jm:2d}): UNSAT={uns:2d}/24 SAT={sat:2d}/24 UNK={unk}/24 sat_t={sat_t} [{time.time()-t_start:.1f}s]", flush=True)


if __name__ == "__main__":
    inspect_t0_5()
    test_all_6_spatial_phases()
