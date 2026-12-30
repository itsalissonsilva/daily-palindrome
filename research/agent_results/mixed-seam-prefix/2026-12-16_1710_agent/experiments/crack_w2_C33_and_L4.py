"""Unit-clause incremental strip rigidity on the surviving non-rigid waves:
  1. w2_C33  (P=12, [9,3,3,9,15,15]) -- all 6 spatial phases / unit t0 = 0..11
  2. L4_2_10 (P=8,  [2,10,10,2])     -- all 4 spatial phases / unit t0 = 0..7
  3. w7_A    (P=32, [9,6,13,6,8,6,13,6,9,12,5,12,10,12,5,12]) -- unit t0 = 0..15
"""
import json
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT / ".tmp" / "lyc48solver"))
sys.path.insert(0, str(ROOT))

import z3 as z
from strip_rigidity_turbo import ring_history_and_right_carries

EV = Path(__file__).resolve().parent.parent / "evidence"


def incremental_rigidity(name, tile, P_pairs, free_list, j_pin_mod=0, timeout_ms=25000):
    L = len(tile)
    hist, b_car, H_car = ring_history_and_right_carries(tile, P_pairs)
    sat_slices = list(range(P_pairs))
    out = []
    for free_cols in free_list:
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
        for t in range(P_pairs):
            r = [var_sum(f"p_{t}_{j}") for j in range(free_cols)]
            r.append(z.BitVecVal(hist[t][j_pin_mod], W))
            rows.append(r)

        for t in range(P_pairs):
            p = rows[t]
            p_nxt = rows[(t + 1) % P_pairs]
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

        # Positive control!
        s.push()
        for t in range(P_pairs):
            for j in range(free_cols):
                s.add(rows[t][j] == z.BitVecVal(hist[t][col_mod[j]], W))
        assert s.check() == z.sat, f"Positive control FAILED for {name}!"
        s.pop()

        jm = col_mod[j_test]
        for t in range(P_pairs):
            if t not in sat_slices:
                s.add(rows[t][j_test] == z.BitVecVal(hist[t][jm], W))

        t0 = time.time()
        nxt_sat, unk = [], []
        for ts in sat_slices:
            s.push()
            s.add(rows[ts][j_test] != z.BitVecVal(hist[ts][jm], W))
            st = s.check()
            s.pop()
            if st == z.sat:
                nxt_sat.append(ts)
            elif st == z.unknown:
                unk.append(ts)
            else:
                s.add(rows[ts][j_test] == z.BitVecVal(hist[ts][jm], W))
        dt = time.time() - t0
        print(f"  {name:10s} P={P_pairs:2d} pin={j_pin_mod} free={free_cols:2d}: UNSAT={P_pairs-len(nxt_sat)-len(unk):2d}/{P_pairs} SAT={nxt_sat} UNK={unk} [{dt:.1f}s]", flush=True)
        out.append({"name": name, "P": P_pairs, "pin": j_pin_mod, "free": free_cols, "sat": nxt_sat, "unk": unk, "sec": round(dt, 1)})
        sat_slices = nxt_sat + unk
        if not sat_slices:
            print(f"  !!! ALL-WIDTH RIGIDITY PROOF FOR {name} P={P_pairs} pin={j_pin_mod} AT free={free_cols} !!!", flush=True)
            break
        if unk and not nxt_sat:
            break
    return out


def main():
    all_res = []
    print("=== 1. w2_C33 (P=12, tile=[9,3,3,9,15,15]) ===", flush=True)
    for pin in (0, 1, 2):
        all_res.extend(incremental_rigidity("w2_C33", [9, 3, 3, 9, 15, 15], 12, [6, 8, 10, 12], j_pin_mod=pin, timeout_ms=25000))

    print("\n=== 2. L4_2_10 (P=8, tile=[2,10,10,2]) ===", flush=True)
    for pin in (0, 1):
        all_res.extend(incremental_rigidity("L4_2_10", [2, 10, 10, 2], 8, [6, 8, 10, 12], j_pin_mod=pin, timeout_ms=25000))

    print("\n=== 3. w7_A (P=32, C0=[6,13,6,8,6,13,6]) ===", flush=True)
    tile_w7A = [9, 6, 13, 6, 8, 6, 13, 6, 9, 12, 5, 12, 10, 12, 5, 12]
    all_res.extend(incremental_rigidity("w7_A", tile_w7A, 32, [6, 8], j_pin_mod=0, timeout_ms=20000))

    (EV / "crack_w2_C33_L4.json").write_text(json.dumps(all_res, indent=2))


if __name__ == "__main__":
    main()
