"""Time-periodic strip rigidity test (generalizing MixedInterior.lean) using fast
zero-multiplier Bool-carry Z3 QF_BV!

Given a periodic wave W with pair-period P_pairs (e.g. P=4 for D=(1,17,17,1),
P=12 for w2_C11/w2_C33/w2_C1515, P=48 for primary w5 I_0):
Consider a strip of W_cols columns (j = 0 .. W_cols - 1) evolving periodically
over P_pairs GS pairs in FIXED coordinates:
  - Rightmost `c_match` columns (j = W_cols - c_match .. W_cols - 1) are PINNED
    to the exact wave values W_hist[t][j] for ALL t = 0 .. P_pairs - 1!
  - Left `W_cols - c_match` columns (j = 0 .. W_cols - c_match - 1) are FREE
    variables in 0..18 at EVERY t = 0 .. P_pairs - 1, with time-periodic wrap
    row[P_pairs] == row[0]!
  - Left boundary inputs (f_in, pending high digit d_hi_left in 0..9, F_in)
    and right boundary inputs (b_in, H_in) are COMPLETELY FREE at every pair!
  - Ask: Can the column immediately left of the matched region (`j_test = W_cols - c_match - 1`)
    DIFFER from the wave at ANY time t = 0 .. P_pairs - 1?!
    (Actually, even simpler: require `row[0][j_test] != wave[0][j_test]` — wait:
     if column j_test differs at SOME time t0, by rotating t0 -> 0 we can test
     `Or_t (row[t][j_test] != wave[t][j_test])` directly in ONE query!)

SOUNDNESS:
  If UNSAT for ANY (W_cols, c_match), then in ANY P_pairs-periodic half-line
  ending in W^inf (of ANY width n >= 1!!), once c_match consecutive columns match
  the wave at all times (which ALWAYS holds far enough into the tail W^inf!),
  the column to their left MUST ALSO match the wave at all times!
  Wait: what about when the strip reaches the physical left edge (j < W_cols - c_match)?
  Remember THREE_BOUNDARY.md §6 line 162: you can pad to the left of the physical
  units edge j = 0 by ZEROS (since q_0 = 8 = 7 + 1 has pending digit 1, and H_0 = 0
  so padding stays 0 forever)!
  Therefore, UNSAT at ANY (W_cols, c_match) implies by induction that column 0
  (physical outer sum 17) must equal the wave — CONTRADICTION whenever 17 does
  not match the wave's period-P_pairs orbit at column 0 -> UNCONDITIONAL ALL-WIDTH
  IMPOSSIBILITY FOR THAT CLOCK P_pairs!!

First unit-tests on D = (1, 17, 17, 1) (P_pairs=4, W_cols=14, c_match=4) to verify
exact agreement with formal/Continuum/MixedInterior.lean!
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
from research.self_similar_interior import complement, ring_pair

EV = Path(__file__).resolve().parent.parent / "evidence"


def ring_history(tile, P_pairs):
    p = list(tile)
    hist = []
    for _ in range(P_pairs):
        hist.append(list(p))
        _, p = ring_pair(p)
    assert p == list(tile), f"Tile {tile} did not close at P_pairs={P_pairs} (got {p})"
    return hist


def test_strip_rigidity(name, tile, P_pairs, W_cols, c_match, timeout_ms=25000):
    hist = ring_history(tile, P_pairs)
    L = len(tile)
    j_test = W_cols - c_match - 1
    assert j_test >= 0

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

    # Build periodic rows[0..P_pairs-1], each of length W_cols
    # Pin rightmost c_match columns (indices W_cols-c_match .. W_cols-1) to hist[t][j % L]
    rows = []
    for t in range(P_pairs):
        r = []
        for j in range(W_cols):
            if j >= W_cols - c_match:
                r.append(z.BitVecVal(hist[t][j % L], W))
            else:
                r.append(var_sum(f"p_{t}_{j}"))
        rows.append(r)

    # Pair transitions t -> (t+1) % P_pairs
    for t in range(P_pairs):
        p = rows[t]
        p_nxt = rows[(t + 1) % P_pairs]
        f_in = z.Bool(f"fin_{t}")
        b_in = z.Bool(f"bin_{t}")
        d_lo, _ = emit(p, f_in)
        d_hi, _ = emit_rev(p, b_in)
        pen = var_dig(f"pen_{t}")
        q_raw = [d_lo[0] + pen] + [d_lo[j] + d_hi[j - 1] for j in range(1, W_cols)]
        q = [var_sum(f"q_{t}_{j}") for j in range(W_cols)]
        for j in range(W_cols):
            s.add(q[j] == q_raw[j])

        F_in = z.Bool(f"Fin_{t}")
        H_in = z.Bool(f"Hin_{t}")
        g, _ = emit(q, F_in)
        h_d, _ = emit_rev(q, H_in)
        for j in range(W_cols):
            s.add(g[j] + h_d[j] == p_nxt[j])

    # Require column j_test to DIFFER from wave at SOME time t in 0..P_pairs-1!
    diffs = [rows[t][j_test] != z.BitVecVal(hist[t][j_test % L], W) for t in range(P_pairs)]
    s.add(z.Or(*diffs))

    t0 = time.time()
    st = s.check()
    dt = time.time() - t0
    info = None
    if st == z.sat:
        m = s.model()
        col_trace = [m.eval(rows[t][j_test]).as_long() for t in range(P_pairs)]
        exp_trace = [hist[t][j_test % L] for t in range(P_pairs)]
        row0 = [m.eval(v).as_long() if not z.is_bv_value(v) else v.as_long() for v in rows[0]]
        info = {"row0": row0, "col_trace": col_trace[:12], "exp_trace": exp_trace[:12]}
    print(f"STRIP {name:12s} P={P_pairs:2d} W={W_cols:2d} c={c_match} (free={W_cols-c_match:2d}): {str(st):7s} [{dt:6.2f}s]" +
          (f" row0={info['row0']}" if info else ""), flush=True)
    return str(st), dt, info


def main():
    results = []
    # 1. Unit test reproducing MixedInterior.lean: D = (1, 17, 17, 1), P=4, W=14, c=4!
    print("=== 1. Unit test reproducing MixedInterior.lean (D=(1,17,17,1), P=4) ===", flush=True)
    for W_cols in (6, 10, 14):
        st, dt, info = test_strip_rigidity("D_1_17_17_1", [1, 17, 17, 1], 4, W_cols, 4, timeout_ms=20000)
        results.append({"name": "D_1_17_17_1", "P": 4, "W": W_cols, "c": 4, "status": st, "sec": round(dt, 2)})

    # 2. Test our 3 newly discovered non-rigid w=2 mixed-seam waves at P=12 (F=6 frames)!
    print("\n=== 2. Time-periodic strip rigidity on w=2 mixed-seam waves (P=12 pairs = 6 frames) ===", flush=True)
    w2_waves = [
        ("w2_C11", [9, 1, 1, 9, 17, 17]),
        ("w2_C33", [9, 3, 3, 9, 15, 15]),
        ("w2_C1515", [9, 15, 15, 9, 3, 3]),
    ]
    for name, tile in w2_waves:
        for W_cols, c_match in [(6, 4), (8, 4), (10, 4), (12, 4), (14, 6)]:
            st, dt, info = test_strip_rigidity(name, tile, 12, W_cols, c_match, timeout_ms=20000)
            results.append({"name": name, "P": 12, "W": W_cols, "c": c_match, "status": st, "sec": round(dt, 2), "info": info})
            if st == "unsat":
                print(f"  !!! ALL-WIDTH RIGIDITY PROOF FOUND FOR {name} AT P=12 (W={W_cols}, c={c_match}) !!!", flush=True)
                break
            if st == "unknown":
                break

    # 3. Test primary w=5 wave I_0 at P=48 (F=24 frames) for small W first!
    print("\n=== 3. Time-periodic strip rigidity on primary w=5 I_0 (P=48 pairs = 24 frames) ===", flush=True)
    I0 = [9] + list(W5_C0) + [9] + complement(W5_C0)
    for W_cols, c_match in [(5, 4), (6, 4), (7, 4), (8, 4), (10, 4)]:
        st, dt, info = test_strip_rigidity("w5_I0", I0, 48, W_cols, c_match, timeout_ms=30000)
        results.append({"name": "w5_I0", "P": 48, "W": W_cols, "c": c_match, "status": st, "sec": round(dt, 2), "info": info})
        if st == "unsat":
            print(f"  !!! ALL-WIDTH RIGIDITY PROOF FOUND FOR PRIMARY w5_I0 AT P=48 (W={W_cols}, c={c_match}) !!!", flush=True)
            break
        if st == "unknown":
            break

    (EV / "strip_rigidity_results.json").write_text(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
