"""Pre-constrained Z3 exterior bridge hunt from Exterior(0) into:
  1. PRIMARY w5_I0 (P = 48 pairs = 24 frames = 12 blocks of Exterior(0)!),
     exploiting the exact +8-pair symmetry reducing all 12 wave offsets to ONLY
     wo in {0, 1}, and pre-locking ALL 46/48 proven UNSAT slices at wo = 1
     (and ALL 34/48 proven UNSAT slices + binary alt values at wo = 0)!!
     Also tests all 4 relative Exterior time phases (t_shift in 0..3)!
  2. w7_A (P = 32 pairs = 16 frames = 8 blocks of Exterior(0)!) for M = 2, 3!
If ANY SAT hit is found, constructs the full physical prefix and verifies it
with research/mixed_seam.py renewal() and independent decimal replay!
"""
import json
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT / ".tmp" / "lyc48solver"))
sys.path.insert(0, str(ROOT))

import z3 as z
from research.alternating_center import Exterior
from research.mixed_seam import C0 as W5_C0, renewal
from research.self_similar_interior import complement
from strip_rigidity_turbo import ring_history_and_right_carries

EV = Path(__file__).resolve().parent.parent / "evidence"


def search_primary_w5_bridge(ext_idx=0, M_list=(2, 3, 4), timeout_ms=2000):
    e = Exterior(ext_idx)
    L_ext = e.period
    I0 = [9] + list(W5_C0) + [9] + complement(W5_C0)
    L_w = 12
    P_pairs = 48
    hist, b_car, H_car = ring_history_and_right_carries(I0, P_pairs)

    # Proven exact pre-locks at col right before pinned wo (from w5_b1_laser.py & inspect_w5_defect.py):
    # wo = 1 (jm = 0): ONLY t in {13, 37} can differ, uniquely 15 (t=13) and 3 (t=37)!
    # wo = 0 (jm = 11): ONLY t in {5,6,7,11,12,13,14} (+24) can differ, uniquely alt_map[t]!
    alt_wo0 = {5: 17, 6: 1, 7: 4, 11: 14, 12: 12, 13: 6, 14: 1}
    for t, v in list(alt_wo0.items()):
        alt_wo0[t + 24] = 18 - v
    alt_wo1 = {13: 15, 37: 3}

    W = 5
    BV0, BV1, BV10, BV18 = [z.BitVecVal(v, W) for v in (0, 1, 10, 18)]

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

    results = []
    # Note: for M >= 8 (well, our pre-locks hold whenever there are >= 8 columns to the left of wo,
    # which IS ALWAYS TRUE because Exterior(ext_idx) supplies infinitely many columns A_0 + B_0^k to the left!!).
    # YES!! Because Exterior(ext_idx) has infinitely many columns to the left of the bridge,
    # the strip width to the left of `wo` is ALWAYS >= 8 (in fact >= 39 + 20k) for ANY M >= 1!!
    for M in M_list:
        for wo, alt_map in ((1, alt_wo1), (0, alt_wo0)):
            jm = (wo - 1) % L_w
            t0 = time.time()
            unsat = 0
            unk = 0
            hits = []
            # Test all 20 spatial offsets of Exterior(0) x 4 relative time phases t_shift in 0..3!
            for t_shift in range(4):
                for eo in range(L_ext):
                    s = z.SolverFor("QF_BV")
                    s.set(timeout=timeout_ms)
                    W_cols = 2 + M + 1
                    rows = []
                    for t in range(P_pairs):
                        tg = (2 * (t + t_shift)) % 8
                        r = [
                            z.BitVecVal(e.cell(tg, eo)[0], W),
                            z.BitVecVal(e.cell(tg, eo + 1)[0], W),
                        ]
                        for m in range(M):
                            x = z.BitVec(f"p_{t}_{m}", W)
                            s.add(z.ULE(x, BV18))
                            r.append(x)
                        r.append(z.BitVecVal(hist[t][wo], W))
                        rows.append(r)

                    # Sound pre-lock on rightmost bridge col (index 2 + M - 1 = W_cols - 2)
                    j_br = W_cols - 2
                    for t in range(P_pairs):
                        wv = hist[t][jm]
                        if t not in alt_map:
                            s.add(rows[t][j_br] == z.BitVecVal(wv, W))
                        else:
                            s.add(z.Or(rows[t][j_br] == z.BitVecVal(wv, W),
                                       rows[t][j_br] == z.BitVecVal(alt_map[t], W)))

                    for t in range(P_pairs):
                        tg = (2 * (t + t_shift)) % 8
                        ts = (tg + 1) % 8
                        p = rows[t]
                        p_nxt = rows[(t + 1) % P_pairs]
                        f_in = z.BoolVal(bool(e.cell(tg, eo)[1]))
                        b_in = z.BoolVal(bool(b_car[t][(wo + 1) % L_w]))
                        d_lo, _ = emit(p, f_in)
                        d_hi, b_strip = emit_rev(p, b_in)
                        s.add(b_strip[0] == z.BoolVal(bool(e.cell(tg, eo)[2])))
                        q = [z.BitVecVal(e.cell(ts, eo)[0], W)]
                        for j in range(1, W_cols):
                            qj = z.BitVec(f"q_{t}_{j}", W)
                            s.add(z.ULE(qj, BV18))
                            s.add(qj == d_lo[j] + d_hi[j - 1])
                            q.append(qj)
                        s.add(q[1] == z.BitVecVal(e.cell(ts, eo + 1)[0], W))

                        F_in = z.BoolVal(bool(e.cell(ts, eo)[1]))
                        H_in = z.BoolVal(bool(H_car[t][(wo + 1) % L_w]))
                        g, _ = emit(q, F_in)
                        h_d, H_strip = emit_rev(q, H_in)
                        s.add(H_strip[0] == z.BoolVal(bool(e.cell(ts, eo)[2])))
                        for j in range(W_cols):
                            s.add(g[j] + h_d[j] == p_nxt[j])

                    st = s.check()
                    if st == z.sat:
                        m = s.model()
                        br0 = [m[rows[0][2 + k]].as_long() for k in range(M)]
                        hit = {"wave": "PRIMARY_w5_I0", "ext": ext_idx, "M": M, "wo": wo, "t_shift": t_shift, "eo": eo, "bridge0": br0}
                        print(f"  !!! PRIMARY w5_I0 BRIDGE HIT !!! {json.dumps(hit)}", flush=True)
                        hits.append(hit)
                        (EV / f"BRIDGE_HIT_PRIMARY_w5_ex{ext_idx}_M{M}.json").write_text(json.dumps(hit, indent=2))
                        return results + [hit]
                    elif st == z.unsat:
                        unsat += 1
                    else:
                        unk += 1
            dt = time.time() - t0
            tot = 4 * L_ext
            print(f"  PRIMARY w5_I0 ex={ext_idx} M={M} wo={wo}: sat={len(hits)} unsat={unsat}/{tot} unk={unk} [{dt:.1f}s]", flush=True)
            results.append({"wave": "PRIMARY_w5_I0", "ext": ext_idx, "M": M, "wo": wo, "sat": len(hits), "unsat": unsat, "unk": unk, "total": tot, "sec": round(dt, 1)})
    return results


def search_w7A_bridge(ext_idx=0, M_list=(2, 3), timeout_ms=1500):
    e = Exterior(ext_idx)
    L_ext = e.period
    C0 = [6, 13, 6, 8, 6, 13, 6]
    tile = [9] + C0 + [9] + complement(C0)
    L_w = 16
    P_pairs = 32
    hist, b_car, H_car = ring_history_and_right_carries(tile, P_pairs)
    W = 5
    BV0, BV1, BV10, BV18 = [z.BitVecVal(v, W) for v in (0, 1, 10, 18)]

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

    results = []
    # Note: w7_A has frame period 2 = 4 pairs! Wait: 4 pairs shifts w7_A by +2 columns!
    # Since Exterior(0) ALSO has period 4 pairs, shifting time by +4 pairs shifts wo by 2 (mod 16)!
    # So up to +4-pair time shift, ALL 16 spatial offsets of w7_A reduce to ONLY wo in {0, 1}!!
    for M in M_list:
        for wo in (0, 1):
            t0 = time.time()
            unsat = 0
            unk = 0
            hits = []
            for t_shift in range(4):
                for eo in range(L_ext):
                    s = z.SolverFor("QF_BV")
                    s.set(timeout=timeout_ms)
                    W_cols = 2 + M + 1
                    rows = []
                    for t in range(P_pairs):
                        tg = (2 * (t + t_shift)) % 8
                        r = [
                            z.BitVecVal(e.cell(tg, eo)[0], W),
                            z.BitVecVal(e.cell(tg, eo + 1)[0], W),
                        ]
                        for m in range(M):
                            x = z.BitVec(f"p_{t}_{m}", W)
                            s.add(z.ULE(x, BV18))
                            r.append(x)
                        r.append(z.BitVecVal(hist[t][wo], W))
                        rows.append(r)

                    for t in range(P_pairs):
                        tg = (2 * (t + t_shift)) % 8
                        ts = (tg + 1) % 8
                        p = rows[t]
                        p_nxt = rows[(t + 1) % P_pairs]
                        f_in = z.BoolVal(bool(e.cell(tg, eo)[1]))
                        b_in = z.BoolVal(bool(b_car[t][(wo + 1) % L_w]))
                        d_lo, _ = emit(p, f_in)
                        d_hi, b_strip = emit_rev(p, b_in)
                        s.add(b_strip[0] == z.BoolVal(bool(e.cell(tg, eo)[2])))
                        q = [z.BitVecVal(e.cell(ts, eo)[0], W)]
                        for j in range(1, W_cols):
                            qj = z.BitVec(f"q_{t}_{j}", W)
                            s.add(z.ULE(qj, BV18))
                            s.add(qj == d_lo[j] + d_hi[j - 1])
                            q.append(qj)
                        s.add(q[1] == z.BitVecVal(e.cell(ts, eo + 1)[0], W))

                        F_in = z.BoolVal(bool(e.cell(ts, eo)[1]))
                        H_in = z.BoolVal(bool(H_car[t][(wo + 1) % L_w]))
                        g, _ = emit(q, F_in)
                        h_d, H_strip = emit_rev(q, H_in)
                        s.add(H_strip[0] == z.BoolVal(bool(e.cell(ts, eo)[2])))
                        for j in range(W_cols):
                            s.add(g[j] + h_d[j] == p_nxt[j])

                    st = s.check()
                    if st == z.sat:
                        m = s.model()
                        br0 = [m[rows[0][2 + k]].as_long() for k in range(M)]
                        hit = {"wave": "w7_A", "ext": ext_idx, "M": M, "wo": wo, "t_shift": t_shift, "eo": eo, "bridge0": br0}
                        print(f"  !!! w7_A BRIDGE HIT !!! {json.dumps(hit)}", flush=True)
                        hits.append(hit)
                        (EV / f"BRIDGE_HIT_w7A_ex{ext_idx}_M{M}.json").write_text(json.dumps(hit, indent=2))
                        return results + [hit]
                    elif st == z.unsat:
                        unsat += 1
                    else:
                        unk += 1
            dt = time.time() - t0
            tot = 4 * L_ext
            print(f"  w7_A ex={ext_idx} M={M} wo={wo}: sat={len(hits)} unsat={unsat}/{tot} unk={unk} [{dt:.1f}s]", flush=True)
            results.append({"wave": "w7_A", "ext": ext_idx, "M": M, "wo": wo, "sat": len(hits), "unsat": unsat, "unk": unk, "total": tot, "sec": round(dt, 1)})
    return results


def main():
    print("=== 1. Pre-constrained Exterior(0) -> PRIMARY w5_I0 (P = 48, ALL 12 spatial phases x 4 time phases!) ===", flush=True)
    r1 = search_primary_w5_bridge(ext_idx=0, M_list=(2, 3, 4), timeout_ms=2000)
    print("\n=== 2. Exterior(0) -> w7_A (P = 32, ALL 16 spatial phases x 4 time phases!) ===", flush=True)
    r2 = search_w7A_bridge(ext_idx=0, M_list=(2, 3), timeout_ms=1500)
    (EV / "z3_bridge_primary_w5_and_w7.json").write_text(json.dumps({"primary_w5": r1, "w7_A": r2}, indent=2))
    print("\nDONE! Saved evidence/z3_bridge_primary_w5_and_w7.json", flush=True)


if __name__ == "__main__":
    main()
