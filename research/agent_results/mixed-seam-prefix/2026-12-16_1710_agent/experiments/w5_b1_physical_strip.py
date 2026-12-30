"""Fixed-coordinate 48-pair periodic strip Z3 solver for PHYSICAL-EDGE primary w5_I0 (b = 1)!

Why this is 10x smaller and 100x tighter than growing-triangle Z3:
  - Total columns = n + 1 (NOT n + 24!).
  - Columns 0, 1, 2 are FIXED CONSTANTS (outer triple 4-cycle!) for ALL 48 pairs!
  - Column n is FIXED CONSTANT (I_0[0] = 9 orbit) with exact right carries b_car, H_car!
  - Column n - 1 is PRE-CONSTRAINED by our proven free=5 rigidity theorem:
      * 34/48 pairs FIXED EQUAL to wave I_0[11]
      * 14/48 pairs restricted to the exact 2-element set {wave, alt}!
  - ALSO tests Exterior(0, 2) -> w5_I0 (P = 48) with ONLY M = 2..8 free bridge columns!

Any SAT hit is IMMEDIATELY verified via `research.check_seam_witness.verify`!
"""
import json
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT / ".tmp" / "lyc48solver"))
sys.path.insert(0, str(ROOT))

import z3 as z
from research.check_seam_witness import verify as check_witness_verify
from research.mixed_seam import C0 as W5_C0
from research.self_similar_interior import complement
from strip_rigidity_turbo import ring_history_and_right_carries
from z3_exterior_bridge import exterior_cut_trace

EV = Path(__file__).resolve().parent.parent / "evidence"
FRONT = [(17, 13, 14), (17, 5, 0), (17, 6, 11), (17, 8, 17)]
I0 = [9] + list(W5_C0) + [9] + complement(W5_C0)
ALT_MAP_PIN0 = {5: 17, 6: 1, 7: 4, 11: 14, 12: 12, 13: 6, 14: 1}
for _t, _v in list(ALT_MAP_PIN0.items()):
    ALT_MAP_PIN0[_t + 24] = 18 - _v


def solve_w5_physical_strip(n, front_ph, timeout_ms=20000):
    """Test whether a length-n prefix A (followed by I_0^inf) is 48-pair periodic."""
    P = 48
    hist, b_car, H_car = ring_history_and_right_carries(I0, P)
    W_cols = n + 1  # cols 0..n-1 are A, col n is pinned to I_0[0] (j_pin_mod=0)
    right_nbr_mod = 1

    W = 5
    BV0, BV1, BV8, BV10, BV17, BV18 = [z.BitVecVal(v, W) for v in (0, 1, 8, 10, 17, 18)]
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

    rows = []
    for t in range(P):
        tr = FRONT[(front_ph + t) % 4]
        r = [BV17, z.BitVecVal(tr[1], W), z.BitVecVal(tr[2], W)]
        for j in range(3, n):
            r.append(var_sum(f"p_{t}_{j}"))
        r.append(z.BitVecVal(hist[t][0], W))
        # Pre-constrain col n-1 using our proven free=5 rigidity theorem (holds for ALL n >= 5,
        # and even n < 5 by zero-padding to the left of physical edge 0!)
        if n >= 4:
            wv = hist[t][11]
            if t not in ALT_MAP_PIN0:
                s.add(r[n - 1] == z.BitVecVal(wv, W))
            else:
                s.add(z.Or(r[n - 1] == z.BitVecVal(wv, W), r[n - 1] == z.BitVecVal(ALT_MAP_PIN0[t], W)))
        rows.append(r)

    # Also enforce non-minimality avoidance? No, keep 100% general!
    for t in range(P):
        p = rows[t]
        p_nxt = rows[(t + 1) % P]
        d_lo, _ = emit(p, False)
        d_hi, _ = emit_rev(p, bool(b_car[t][right_nbr_mod]))
        q_raw = [BV8] + [d_lo[j] + d_hi[j - 1] for j in range(1, W_cols)]
        q = [BV8] + [var_sum(f"q_{t}_{j}") for j in range(1, W_cols)]
        for j in range(1, W_cols):
            s.add(q[j] == q_raw[j])
        g, _ = emit(q, False)
        h_d, _ = emit_rev(q, bool(H_car[t][right_nbr_mod]))
        for j in range(W_cols):
            s.add(g[j] + h_d[j] == p_nxt[j])

    t0 = time.time()
    st = s.check()
    dt = time.time() - t0
    if st == z.sat:
        m = s.model()
        a0 = [m.eval(rows[0][j]).as_long() if not z.is_bv_value(rows[0][j]) else rows[0][j].as_long() for j in range(n)]
        return "sat", a0, dt
    return str(st), None, dt


def solve_w5_exterior_bridge(ex_idx, cut_off, sp, M, timeout_ms=4000):
    """Bridge Exterior(ex_idx) at `cut_off` to primary w5_I0 (P = 48 pairs = b = 1) with M free cols!"""
    prefix_E, trace = exterior_cut_trace(ex_idx, cut_off, sp)
    P = 48
    hist, b_car, H_car = ring_history_and_right_carries(I0, P)
    W_cols = M + 1
    right_nbr_mod = 1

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

    rows = []
    for t in range(P):
        r = [var_sum(f"p_{t}_{j}") for j in range(M)] + [z.BitVecVal(hist[t][0], W)]
        # Pre-constrain col M-1 via our proven free=5 rigidity theorem (applies because Exterior extends arbitrarily left!)
        wv = hist[t][11]
        if t not in ALT_MAP_PIN0:
            s.add(r[M - 1] == z.BitVecVal(wv, W))
        else:
            s.add(z.Or(r[M - 1] == z.BitVecVal(wv, W), r[M - 1] == z.BitVecVal(ALT_MAP_PIN0[t], W)))
        rows.append(r)

    for t in range(P):
        p = rows[t]
        p_nxt = rows[(t + 1) % P]
        tr = trace[t % 4]
        d_lo, _ = emit(p, tr["f_in"])
        d_hi, b_c = emit_rev(p, bool(b_car[t][right_nbr_mod]))
        s.add(b_c[0] == z.BoolVal(bool(tr["b_req"])))
        q_raw = [d_lo[0] + z.BitVecVal(tr["d_hi_prev"], W)] + [d_lo[j] + d_hi[j - 1] for j in range(1, W_cols)]
        q = [var_sum(f"q_{t}_{j}") for j in range(W_cols)]
        for j in range(W_cols):
            s.add(q[j] == q_raw[j])
        g, _ = emit(q, tr["F_in"])
        h_d, H_c = emit_rev(q, bool(H_car[t][right_nbr_mod]))
        s.add(H_c[0] == z.BoolVal(bool(tr["H_req"])))
        for j in range(W_cols):
            s.add(g[j] + h_d[j] == p_nxt[j])

    st = s.check()
    if st == z.sat:
        m = s.model()
        B_val = [m.eval(rows[0][j]).as_long() for j in range(M)]
        return "sat", prefix_E + B_val, B_val
    return str(st), None, None


def handle_hit(tag, a0):
    # Append 2 copies of I0 if needed so cap^{24} starts cleanly, or test a0 directly first!
    for extra in (0, 1, 2):
        cand = list(a0) + I0 * extra
        data = {"frames": 24, "b": 1, "prefix": cand}
        try:
            res = check_witness_verify(data)
            print(f"!!! OFFICIAL check_seam_witness PASSED ({tag}, extra={extra}) !!! {res}", flush=True)
            out_p = EV.parent / "WITNESS.json"
            data["seed"] = res["seed"]
            data["tag"] = tag
            out_p.write_text(json.dumps(data, indent=2))
            return True
        except Exception as e:
            print(f"  (extra={extra} failed check_seam_witness: {e})", flush=True)
    return False


def main():
    results = []
    print("=== 1. Fixed-coordinate physical-edge Z3 sweep for primary w5_I0 (b=1, P=48) ===", flush=True)
    for n in [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]:
        u = unk = 0
        t_tot = 0.0
        for ph in range(4):
            st, a0, dt = solve_w5_physical_strip(n, ph, timeout_ms=15000)
            t_tot += dt
            if st == "sat":
                print(f"!!! PHYSICAL STRIP HIT !!! n={n} ph={ph} A={a0}", flush=True)
                if handle_hit(f"phys_n{n}_ph{ph}", a0):
                    return
            elif st == "unsat":
                u += 1
            else:
                unk += 1
        print(f"  PHYS_STRIP n={n:2d}: unsat={u}/4 unk={unk}/4 [{t_tot:.1f}s]", flush=True)
        results.append({"mode": "phys_strip", "n": n, "unsat": u, "unk": unk, "sec": round(t_tot, 1)})
        if unk == 4 and n >= 16:
            break

    print("\n=== 2. Exterior(0, 2) -> primary w5_I0 (b=1, P=48) bridge search ===", flush=True)
    for ex_idx, n_cuts in [(0, 20), (2, 16)]:
        for M in (2, 3, 4, 5, 6):
            t0 = time.time()
            u = unk = 0
            for cut in range(n_cuts):
                for sp in range(4):
                    st, full_A, B_val = solve_w5_exterior_bridge(ex_idx, cut, sp, M, timeout_ms=2500)
                    if st == "sat":
                        print(f"!!! EXTERIOR BRIDGE HIT !!! ex={ex_idx} cut={cut} sp={sp} M={M} B={B_val}", flush=True)
                        if handle_hit(f"ext{ex_idx}_cut{cut}_sp{sp}_M{M}", full_A):
                            return
                    elif st == "unsat":
                        u += 1
                    else:
                        unk += 1
            tot = n_cuts * 4
            dt = time.time() - t0
            print(f"  EXT_BRIDGE ex={ex_idx} M={M}: unsat={u}/{tot} unk={unk} [{dt:.1f}s]", flush=True)
            results.append({"mode": "ext_bridge", "ex": ex_idx, "M": M, "unsat": u, "unk": unk, "tot": tot, "sec": round(dt, 1)})
            if unk > tot // 2:
                break

    (EV / "w5_b1_physical_strip.json").write_text(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
