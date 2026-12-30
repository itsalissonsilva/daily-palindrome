"""Exact Z3 QF_BV exterior-to-wave bridge search targeting ONLY the surviving NON-RIGID
short-period waves:
  1. L4_2_10:  [2, 10, 10, 2],   P = 8 pairs (4 frames = 16 additions! ZERO 9s!)
  2. L4_16_8:  [16, 8, 8, 16],   P = 8 pairs (4 frames = 16 additions! ZERO 9s!)
  3. w2_C33:   [9, 3, 3, 9, 15, 15], P = 12 pairs (6 frames = 24 additions)
  4. w2_C1515: [9, 15, 15, 9, 3, 3], P = 12 pairs (6 frames = 24 additions)

For zero-9 waves (L4_2_10, L4_16_8):
  Glue Exterior(ex_idx) at `cut` on the left (exact 4-pair boundary trace!) +
  free bridge B of length M + 1 pinned column of the wave on the right (with exact
  right-boundary carries b_tail[t], H_tail[t] from cyclic_backward_scan!).
  Notice: ONLY M + 1 columns x 8 pairs!! Blazing fast in Z3!
"""
import json
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT / ".tmp" / "lyc48solver"))
sys.path.insert(0, str(ROOT))

import z3 as z
from hunt_zero9_waves import verify_zero9_decimal_witness
from strip_rigidity_turbo import ring_history_and_right_carries
from test_short_waves import build_wave_spec, verify_decimal_witness
from z3_exterior_bridge import exterior_cut_trace, solve_bridge_z3

EV = Path(__file__).resolve().parent.parent / "evidence"


def solve_zero9_bridge_z3(ex_idx, cut_off, sp, tile, P_pairs, M, rot=0, timeout_ms=3000):
    prefix_E, trace = exterior_cut_trace(ex_idx, cut_off, sp)
    L = len(tile)
    rtile = tile[rot:] + tile[:rot]
    hist, b_car, H_car = ring_history_and_right_carries(rtile, P_pairs)
    # Pin 1 column of rtile (index 0 of rtile) at the right end of B!
    # Incoming right carries into that pinned column come from rtile index 1 % L!
    right_idx = 1 % L

    W = 5
    BV0, BV1, BV10, BV18 = [z.BitVecVal(v, W) for v in (0, 1, 10, 18)]
    s = z.SolverFor("QF_BV")
    s.set(timeout=timeout_ms)

    def var_sum(k):
        x = z.BitVec(k, W)
        s.add(z.ULE(x, BV18))
        return x

    def emit(row, lo_bit):
        c = z.BoolVal(bool(lo_bit))
        digits, carries = [], []
        for y in row:
            sv = y + z.If(c, BV1, BV0)
            f = z.UGE(sv, BV10)
            d = z.If(f, sv - BV10, sv)
            digits.append(d)
            carries.append(f)
            c = f
        return digits, carries

    def emit_rev(row, hi_bit):
        d_r, c_r = emit(row[::-1], hi_bit)
        return d_r[::-1], c_r[::-1]

    W_cols = M + 1
    rows = []
    for t in range(P_pairs):
        r = [var_sum(f"p_{t}_{j}") for j in range(M)] + [z.BitVecVal(hist[t][0], W)]
        rows.append(r)

    for t in range(P_pairs):
        p = rows[t]
        p_nxt = rows[(t + 1) % P_pairs]
        tr = trace[t % 4]
        d_lo, _ = emit(p, tr["f_in"])
        d_hi, b_c = emit_rev(p, bool(b_car[t][right_idx]))
        s.add(b_c[0] == z.BoolVal(bool(tr["b_req"])))
        q_raw = [d_lo[0] + z.BitVecVal(tr["d_hi_prev"], W)] + [d_lo[j] + d_hi[j - 1] for j in range(1, W_cols)]
        q = [var_sum(f"q_{t}_{j}") for j in range(W_cols)]
        for j in range(W_cols):
            s.add(q[j] == q_raw[j])
        g, _ = emit(q, tr["F_in"])
        h_d, H_c = emit_rev(q, bool(H_car[t][right_idx]))
        s.add(H_c[0] == z.BoolVal(bool(tr["H_req"])))
        for j in range(W_cols):
            s.add(g[j] + h_d[j] == p_nxt[j])

    st = s.check()
    if st == z.sat:
        m = s.model()
        B_val = [m.eval(rows[0][j]).as_long() for j in range(M)]
        # Full prefix ending right before symmetric `tile`!
        pad = rtile[:(L - rot) % L]
        full_A = prefix_E + B_val + pad
        return "sat", full_A, B_val
    return str(st), None, None


def main():
    results = []
    print("=== 1. Exterior(0, 2) -> L4_2_10 & L4_16_8 (P = 8 pairs!) ===", flush=True)
    for name, tile in [("L4_2_10", [2, 10, 10, 2]), ("L4_16_8", [16, 8, 8, 16])]:
        for ex_idx, n_cuts in [(0, 20), (2, 12)]:
            for M in (2, 3, 4, 5, 6, 7):
                t0 = time.time()
                u = unk = 0
                for cut in range(n_cuts):
                    for sp in (0, 1, 2, 3):
                        for rot in (0, 1, 2, 3):
                            st, full_A, B_val = solve_zero9_bridge_z3(ex_idx, cut, sp, tile, 8, M, rot, timeout_ms=1500)
                            if st == "sat":
                                print(f"!!! HIT !!! {name} ex={ex_idx} cut={cut} sp={sp} rot={rot} M={M} len(A)={len(full_A)} B={B_val}", flush=True)
                                ok = verify_zero9_decimal_witness(full_A, tile, 8)
                                print(f"!!! BIG-INT DECIMAL VERIFIED: {ok} !!!", flush=True)
                                (EV / f"WITNESS_BRIDGE_{name}_ex{ex_idx}_M{M}.json").write_text(json.dumps({
                                    "name": name, "tile": tile, "P_pairs": 8, "ex_idx": ex_idx,
                                    "cut": cut, "sp": sp, "rot": rot, "M": M, "prefix": full_A, "verified": ok
                                }, indent=2))
                                return
                            elif st == "unsat":
                                u += 1
                            else:
                                unk += 1
                tot = n_cuts * 16
                dt = time.time() - t0
                print(f"  {name:8s} ex={ex_idx} M={M}: unsat={u}/{tot} unk={unk} [{dt:.1f}s]", flush=True)
                results.append({"name": name, "ex": ex_idx, "M": M, "unsat": u, "unk": unk, "tot": tot, "sec": round(dt, 1)})
                if unk > tot // 3:
                    break

    print("\n=== 2. Exterior(0, 2) -> w2_C33 & w2_C1515 (P = 12 pairs = F=6!) ===", flush=True)
    for wname, c0 in [("w2_C33", [3, 3]), ("w2_C1515", [15, 15])]:
        spec = build_wave_spec(c0)
        for ex_idx, n_cuts in [(0, 20), (2, 12)]:
            for M in (2, 3, 4, 5):
                t0 = time.time()
                u = unk = 0
                for cut in range(n_cuts):
                    for sp in (0, 1, 2, 3):
                        st, full_A, B_val = solve_bridge_z3(ex_idx, cut, sp, spec, M, 6, 0, timeout_ms=2000)
                        if st == "sat":
                            print(f"!!! HIT !!! {wname} ex={ex_idx} cut={cut} sp={sp} M={M} len(A)={len(full_A)} B={B_val}", flush=True)
                            ok = verify_decimal_witness(spec, full_A, 6, 0)
                            print(f"!!! BIG-INT DECIMAL VERIFIED: {ok} !!!", flush=True)
                            (EV / f"WITNESS_BRIDGE_{wname}_ex{ex_idx}_M{M}.json").write_text(json.dumps({
                                "name": wname, "C0": c0, "frames": 6, "ex_idx": ex_idx,
                                "cut": cut, "sp": sp, "M": M, "prefix": full_A, "verified": ok
                            }, indent=2))
                            return
                        elif st == "unsat":
                            u += 1
                        else:
                            unk += 1
                tot = n_cuts * 4
                dt = time.time() - t0
                print(f"  {wname:8s} ex={ex_idx} M={M}: unsat={u}/{tot} unk={unk} [{dt:.1f}s]", flush=True)
                results.append({"name": wname, "ex": ex_idx, "M": M, "unsat": u, "unk": unk, "tot": tot, "sec": round(dt, 1)})
                if unk > tot // 3:
                    break

    (EV / "z3_bridge_nonrigid.json").write_text(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
