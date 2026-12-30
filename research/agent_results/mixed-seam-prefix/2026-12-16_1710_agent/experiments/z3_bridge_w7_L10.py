"""Test Z3 exterior bridges from Exterior(0) and Exterior(2) into the hottest newly
discovered non-rigid periodic waves:
  - L10_w4_B ([9, 0, 13, 13, 0, 9, 18, 5, 5, 18], P = 20 pairs = 10 frames!)
  - L10_w4_A ([9, 3, 6, 6, 3, 9, 15, 12, 12, 15], P = 20 pairs = 10 frames!)
  - w7_A     ([9, 6,13,6,8,6,13,6, 9, 12,5,12,10,12,5,12], P = 32 pairs = 16 frames!)
  - w7_B     ([9, 5,10,12,14,12,10,5, 9, 13,8,6,4,6,8,13], P = 32 pairs = 16 frames!)
NOTE: For Exterior(0) (period 20, 4 pairs per 8-step block) and Exterior(2) (period 48):
  A stationary bridge of width M columns at fixed coordinate has P_pairs divisible by 4!
  Both P = 20 (5 blocks of 4 pairs!) and P = 32 (8 blocks of 4 pairs!) are divisible by 4!
  WAIT: Does Exterior(0) advance 5 columns per pair? NO! Look at Exterior(0):
  In 4 pairs (8 additions), Exterior(0) shifts the cut by 0 in fixed coordinates! Wait:
  Exterior(0) has A_0 + B_0^k: in 4 pairs (8 additions), A_0 + B_0^k stays A_0 + B_0^k in
  FIXED coordinates from the units end!! (Verified in z3_bridge_w2_C33.py!)
"""
import json
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT / ".tmp" / "lyc48solver"))
sys.path.insert(0, str(ROOT))

import z3 as z
from research.alternating_center import Exterior, column_step
from strip_rigidity_turbo import ring_history_and_right_carries

EV = Path(__file__).resolve().parent.parent / "evidence"


def exterior_col_table(ext_idx):
    """For Exterior(ext_idx), extract the 4-pair cycle of (row, f_out, F_out) in fixed
    units-first coordinates on A_0 + B_0*2!
    Wait: let's match z3_bridge_w2_C33.py's exact convention!
    """
    e = Exterior(ext_idx)
    # e.A[t], e.B[t] for t = 0..7 (t even = growth input, t odd = stay input!)
    # Check: pair p in 0..3 uses t_g = 2*p (growth), t_s = 2*p + 1 (stay).
    # In bulk B[t] (length L_ext): e.cell(t, j) = (letter, f_in_j, b_out_j)!
    return e


def test_exterior_bridge(wave_name, tile, P_pairs, ext_idx, M_bridge, timeout_ms=2500):
    """Search ALL phase pairs (ext_off, wave_off) for a P_pairs-periodic bridge of width
    M_bridge columns connecting Exterior(ext_idx) on the left to periodic wave `tile` on the right!
    """
    e = Exterior(ext_idx)
    L_ext = e.period
    L_w = len(tile)
    hist, b_car, H_car = ring_history_and_right_carries(tile, P_pairs)
    assert P_pairs % 4 == 0

    W = 5
    BV0, BV1, BV9, BV10, BV18 = [z.BitVecVal(v, W) for v in (0, 1, 9, 10, 18)]

    def emit(s, row, lo_bool):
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

    def emit_rev(s, row, hi_bool):
        d_r, c_r = emit(s, row[::-1], hi_bool)
        return d_r[::-1], c_r[::-1]

    # Left boundary: 2 pinned columns from Exterior(ext_idx) at positions (ext_off-1, ext_off)
    # Right boundary: 1 pinned column from wave at position wave_off, with exact right carries!
    # Total strip columns: 2 (ext) + M_bridge (free) + 1 (wave) = M_bridge + 3!
    # Wait: check Exterior's fixed-coordinate bulk evolution:
    # At pair p (time t_g = (2*p) % 8, t_s = (2*p+1) % 8):
    #   Growth input at col j is e.cell(t_g, j)[0], incoming forward carry into j is e.cell(t_g, j)[1],
    #   outgoing backward carry from j is e.cell(t_g, j)[2].
    #   Stay input at col j is e.cell(t_s, j)[0], incoming forward carry into j is e.cell(t_s, j)[1],
    #   outgoing backward carry from j is e.cell(t_s, j)[2].
    # First: POSITIVE CONTROL verifying that M_bridge = 0 inside Exterior(ext_idx) itself is SAT!
    # Wait: in Exterior, `e.cell(t_g, j)` is aligned so that after growth `q[j] = d_lo[j] + d_hi[j-1]`!
    # Let's verify Exterior(ext_idx) self-consistency on 4 columns BEFORE searching!
    for p in range(4):
        tg, ts = 2 * p, 2 * p + 1
        tg_nxt = (2 * p + 2) % 8
        for j in range(L_ext):
            # Growth: d_lo[j] from (e.cell(tg, j)), d_hi[j-1] from (e.cell(tg, j-1))
            val_j, f_in_j, _ = e.cell(tg, j)
            val_jm1, _, b_out_jm1 = e.cell(tg, j - 1)
            # Wait: in e.tables, reverse[k] is b_out[k] (leaving k leftward), so b_in into j-1 is reverse[j]!
            _, _, b_in_jm1 = e.cell(tg, j)
            d_lo_j = (val_j + f_in_j) % 10
            d_hi_jm1 = (val_jm1 + b_in_jm1) % 10
            q_j = e.cell(ts, j)[0]
            assert d_lo_j + d_hi_jm1 == q_j, f"Ext {ext_idx} growth mismatch at p={p} j={j}"

    sat_hits = []
    unsat = 0
    unk = 0
    t_start = time.time()
    # Note: for wave with time shift symmetry or self-complementarity, test ALL ext_off in 0..L_ext-1
    # and wave_off in 0..(L_w // 2 - 1) (if self-complementary) or 0..L_w-1!
    is_self_comp = (L_w % 2 == 0 and tile[:L_w // 2] == [18 - x for x in tile[L_w // 2:]])
    wave_offs = range(L_w // 2) if is_self_comp else range(L_w)

    for eo in range(L_ext):
        for wo in wave_offs:
            s = z.SolverFor("QF_BV")
            s.set(timeout=timeout_ms)
            W_cols = 2 + M_bridge + 1
            rows = []
            for t in range(P_pairs):
                tg = (2 * t) % 8
                r = [
                    z.BitVecVal(e.cell(tg, eo)[0], W),
                    z.BitVecVal(e.cell(tg, eo + 1)[0], W),
                ]
                for m in range(M_bridge):
                    x = z.BitVec(f"p_{t}_{m}", W)
                    s.add(z.ULE(x, BV18))
                    r.append(x)
                r.append(z.BitVecVal(hist[t][wo], W))
                rows.append(r)

            for t in range(P_pairs):
                tg, ts = (2 * t) % 8, (2 * t + 1) % 8
                p = rows[t]
                p_nxt = rows[(t + 1) % P_pairs]
                f_in = z.BoolVal(bool(e.cell(tg, eo)[1]))
                b_in = z.BoolVal(bool(b_car[t][(wo + 1) % L_w]))
                d_lo, _ = emit(s, p, f_in)
                d_hi, b_car_strip = emit_rev(s, p, b_in)
                # Leftmost exterior backward carry MUST match e.cell(tg, eo)[2]!
                s.add(b_car_strip[0] == z.BoolVal(bool(e.cell(tg, eo)[2])))
                # Growth q[0] matches Exterior(ts, eo)!
                q = [z.BitVecVal(e.cell(ts, eo)[0], W)]
                for j in range(1, W_cols):
                    qj = z.BitVec(f"q_{t}_{j}", W)
                    s.add(z.ULE(qj, BV18))
                    s.add(qj == d_lo[j] + d_hi[j - 1])
                    q.append(qj)
                # Also q[1] must match Exterior(ts, eo + 1)!
                s.add(q[1] == z.BitVecVal(e.cell(ts, eo + 1)[0], W))

                F_in = z.BoolVal(bool(e.cell(ts, eo)[1]))
                H_in = z.BoolVal(bool(H_car[t][(wo + 1) % L_w]))
                g, _ = emit(s, q, F_in)
                h_d, H_car_strip = emit_rev(s, q, H_in)
                s.add(H_car_strip[0] == z.BoolVal(bool(e.cell(ts, eo)[2])))
                for j in range(W_cols):
                    s.add(g[j] + h_d[j] == p_nxt[j])

            st = s.check()
            if st == z.sat:
                m = s.model()
                bridge0 = [m[rows[0][2 + k]].as_long() for k in range(M_bridge)]
                hit = {"wave": wave_name, "P": P_pairs, "ext": ext_idx, "M": M_bridge, "eo": eo, "wo": wo, "bridge0": bridge0}
                print(f"  !!! BRIDGE SAT HIT !!! {json.dumps(hit)}", flush=True)
                sat_hits.append(hit)
                (EV / f"BRIDGE_HIT_{wave_name}_ex{ext_idx}_M{M_bridge}.json").write_text(json.dumps(hit, indent=2))
            elif st == z.unsat:
                unsat += 1
            else:
                unk += 1
    dt = time.time() - t_start
    tot = L_ext * len(wave_offs)
    print(f"  {wave_name:10s} P={P_pairs:2d} ex={ext_idx} M={M_bridge}: sat={len(sat_hits)} unsat={unsat}/{tot} unk={unk} [{dt:.1f}s]", flush=True)
    return {"wave": wave_name, "P": P_pairs, "ext": ext_idx, "M": M_bridge, "sat": sat_hits, "unsat": unsat, "unk": unk, "total": tot, "sec": round(dt, 1)}


def main():
    waves = [
        ("L10_w4_B", [9, 0, 13, 13, 0, 9, 18, 5, 5, 18], 20),
        ("L10_w4_A", [9, 3, 6, 6, 3, 9, 15, 12, 12, 15], 20),
        ("L5_1_7",   [1, 7, 8, 7, 1], 20),
        ("w7_A",     [9, 6, 13, 6, 8, 6, 13, 6, 9, 12, 5, 12, 10, 12, 5, 12], 32),
        ("w7_B",     [9, 5, 10, 12, 14, 12, 10, 5, 9, 13, 8, 6, 4, 6, 8, 13], 32),
    ]
    results = []
    for name, tile, P in waves:
        for ex in (0, 2):
            for M in (2, 3, 4):
                r = test_exterior_bridge(name, tile, P, ex, M, timeout_ms=2000)
                results.append(r)
                if r["sat"]:
                    (EV / "z3_bridge_w7_L10.json").write_text(json.dumps(results, indent=2))
                    return
    (EV / "z3_bridge_w7_L10.json").write_text(json.dumps(results, indent=2))
    print("\nDONE! Saved evidence/z3_bridge_w7_L10.json", flush=True)


if __name__ == "__main__":
    main()
