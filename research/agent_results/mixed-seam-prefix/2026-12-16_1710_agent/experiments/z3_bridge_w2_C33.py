"""Inspect the non-rigid free=12 SAT model of w2_C33 (P=12, tile=[9,3,3,9,15,15])
AND run fast pre-constrained Z3 exterior-bridge search Exterior(0, 2) -> w2_C33 / w2_C1515!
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
from test_short_waves import build_wave_spec, verify_decimal_witness
from z3_exterior_bridge import exterior_cut_trace

EV = Path(__file__).resolve().parent.parent / "evidence"


def inspect_w2_C33_sat_model():
    print("=== 1. Inspecting w2_C33 (P=12, pin=0, free=8) SAT defect at t=5 ===", flush=True)
    tile = [9, 3, 3, 9, 15, 15]
    P, L = 12, 6
    hist, b_car, H_car = ring_history_and_right_carries(tile, P)
    free_cols = 8
    W_cols = free_cols + 1
    j_test = free_cols - 1
    col_mod = [(0 - (free_cols - j)) % L for j in range(W_cols)]

    W = 5
    BV0, BV1, BV9, BV10, BV18 = [z.BitVecVal(v, W) for v in (0, 1, 9, 10, 18)]
    s = z.SolverFor("QF_BV")
    def vs(k): x = z.BitVec(k, W); s.add(z.ULE(x, BV18)); return x
    def vd(k): x = z.BitVec(k, W); s.add(z.ULE(x, BV9)); return x
    def emit(row, lo):
        c = lo; ds, cs = [], []
        for y in row:
            sv = y + z.If(c, BV1, BV0); f = z.UGE(sv, BV10); ds.append(z.If(f, sv - BV10, sv)); cs.append(f); c = f
        return ds, cs
    def emitr(row, hi): dr, cr = emit(row[::-1], hi); return dr[::-1], cr[::-1]

    rows = [[vs(f"p_{t}_{j}") for j in range(free_cols)] + [z.BitVecVal(hist[t][0], W)] for t in range(P)]
    for t in range(P):
        p, pn = rows[t], rows[(t + 1) % P]
        dl, _ = emit(p, z.Bool(f"fin_{t}"))
        dh, _ = emitr(p, z.BoolVal(bool(b_car[t][1])))
        q = [vs(f"q_{t}_{j}") for j in range(W_cols)]
        s.add(q[0] == dl[0] + vd(f"pen_{t}"))
        for j in range(1, W_cols): s.add(q[j] == dl[j] + dh[j - 1])
        g, _ = emit(q, z.Bool(f"Fin_{t}"))
        hd, _ = emitr(q, z.BoolVal(bool(H_car[t][1])))
        for j in range(W_cols): s.add(g[j] + hd[j] == pn[j])

    jm = col_mod[j_test]
    # Lock the 10/12 UNSAT slices!
    for t in range(P):
        if t not in (5, 11):
            s.add(rows[t][j_test] == z.BitVecVal(hist[t][jm], W))

    # Find ALL allowed_alt at t=5
    wv5 = hist[5][jm]
    alts5 = []
    for v in range(19):
        if v == wv5: continue
        s.push(); s.add(rows[5][j_test] == z.BitVecVal(v, W))
        if s.check() == z.sat: alts5.append(v)
        s.pop()
    print(f"w2_C33 pin=0 free=8 t=5 (wave={wv5}, pin={hist[5][0]}): allowed_alt={alts5}", flush=True)
    return wv5, alts5


def bridge_w2_C33_fast(ex_idx, cut_off, sp, tile, P_pairs, M, wv5, alts5, timeout_ms=2500):
    prefix_E, trace = exterior_cut_trace(ex_idx, cut_off, sp)
    hist, b_car, H_car = ring_history_and_right_carries(tile, P_pairs)
    W_cols = M + 1
    W = 5
    BV0, BV1, BV10, BV18 = [z.BitVecVal(v, W) for v in (0, 1, 10, 18)]
    s = z.SolverFor("QF_BV")
    s.set(timeout=timeout_ms)
    def vs(k): x = z.BitVec(k, W); s.add(z.ULE(x, BV18)); return x
    def emit(row, lo):
        c = z.BoolVal(bool(lo)); ds, cs = [], []
        for y in row:
            sv = y + z.If(c, BV1, BV0); f = z.UGE(sv, BV10); ds.append(z.If(f, sv - BV10, sv)); cs.append(f); c = f
        return ds, cs
    def emitr(row, hi): dr, cr = emit(row[::-1], hi); return dr[::-1], cr[::-1]

    rows = [[vs(f"p_{t}_{j}") for j in range(M)] + [z.BitVecVal(hist[t][0], W)] for t in range(P_pairs)]
    # Sound pre-lock on col M-1 from our proven free=6 theorem (Exterior extends arbitrarily left!)
    for t in range(P_pairs):
        wv = hist[t][5]
        if t not in (5, 11):
            s.add(rows[t][M - 1] == z.BitVecVal(wv, W))
        else:
            allowed = [wv] + ([a if t == 5 else 18 - a for a in alts5])
            s.add(z.Or(*[rows[t][M - 1] == z.BitVecVal(v, W) for v in allowed]))

    for t in range(P_pairs):
        p, pn = rows[t], rows[(t + 1) % P_pairs]
        tr = trace[t % 4]
        dl, _ = emit(p, tr["f_in"])
        dh, bc = emitr(p, b_car[t][1])
        s.add(bc[0] == z.BoolVal(bool(tr["b_req"])))
        q = [vs(f"q_{t}_{j}") for j in range(W_cols)]
        s.add(q[0] == dl[0] + z.BitVecVal(tr["d_hi_prev"], W))
        for j in range(1, W_cols): s.add(q[j] == dl[j] + dh[j - 1])
        g, _ = emit(q, tr["F_in"])
        hd, hc = emitr(q, H_car[t][1])
        s.add(hc[0] == z.BoolVal(bool(tr["H_req"])))
        for j in range(W_cols): s.add(g[j] + hd[j] == pn[j])

    st = s.check()
    if st == z.sat:
        m = s.model()
        B_val = [m.eval(rows[0][j]).as_long() for j in range(M)]
        return "sat", prefix_E + B_val, B_val
    return str(st), None, None


def main():
    wv5, alts5 = inspect_w2_C33_sat_model()
    print("\n=== 2. Pre-constrained Exterior(0, 2) -> w2_C33 & w2_C1515 (P=12, F=6) ===", flush=True)
    out = []
    for name, c0, tile, alt_use in [
        ("w2_C33", [3, 3], [9, 3, 3, 9, 15, 15], alts5),
        ("w2_C1515", [15, 15], [9, 15, 15, 9, 3, 3], [18 - a for a in alts5]),
    ]:
        spec = build_wave_spec(c0)
        for ex_idx, n_cuts in [(0, 20), (2, 24)]:
            for M in (2, 3, 4, 5, 6, 7):
                t0 = time.time()
                u = unk = 0
                for cut in range(n_cuts):
                    for sp in range(4):
                        st, full_A, B_val = bridge_w2_C33_fast(ex_idx, cut, sp, tile, 12, M, wv5, alt_use, timeout_ms=2000)
                        if st == "sat":
                            print(f"!!! BRIDGE HIT !!! {name} ex={ex_idx} cut={cut} sp={sp} M={M} B={B_val}", flush=True)
                            ok = verify_decimal_witness(spec, full_A + tile, 6, 0)
                            print(f"!!! VERIFIED DECIMAL LYCHREL WITNESS: {ok} !!!", flush=True)
                            (EV / f"WITNESS_BRIDGE_{name}_ex{ex_idx}_M{M}.json").write_text(json.dumps({
                                "wave": name, "C0": c0, "tile": tile, "frames": 6, "prefix": full_A + tile, "verified": ok
                            }, indent=2))
                            return
                        elif st == "unsat": u += 1
                        else: unk += 1
                tot = n_cuts * 4
                dt = time.time() - t0
                print(f"  {name:8s} ex={ex_idx} M={M}: unsat={u}/{tot} unk={unk} [{dt:.1f}s]", flush=True)
                out.append({"wave": name, "ex": ex_idx, "M": M, "unsat": u, "unk": unk, "tot": tot, "sec": round(dt, 1)})
                if unk > tot // 2:
                    break
    (EV / "z3_bridge_w2_C33.json").write_text(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
