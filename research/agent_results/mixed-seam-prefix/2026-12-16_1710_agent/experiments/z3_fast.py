"""Fast Z3 QF_BV solver (zero multipliers, Bool carries, pinned front phase & port_law)
for mixed-seam survival and FULL 24-frame return across widths n = 10..48!
"""
import json
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT / ".tmp" / "lyc48solver"))
sys.path.insert(0, str(ROOT))

import z3 as z
from research.mixed_seam import C0, CYCLE, cap, complement, requirement

I0 = [9] + C0 + [9] + complement(C0)
FRONT = [(17, 13, 14), (17, 5, 0), (17, 6, 11), (17, 8, 17)]
REQ = [requirement(t) for t in range(8)]
MID_HI = [int(CYCLE[t][2][0] > 9) for t in range(8)]


def allowed_X(t):
    flip = 1 if (t % 8) >= 4 else 0
    j = t % 4
    base = {0: (3, 7), 1: (0,), 2: (3, 7), 3: (5,)}[j]
    return [18 - x if flip else x for x in base]


def build_fast_model(n, frames, require_return=False, front_phase=None,
                     use_port_x=True, timeout_ms=30000):
    s = z.SolverFor("QF_BV")
    if timeout_ms:
        s.set(timeout=timeout_ms)

    W = 5
    BV0 = z.BitVecVal(0, W)
    BV1 = z.BitVecVal(1, W)
    BV8 = z.BitVecVal(8, W)
    BV9 = z.BitVecVal(9, W)
    BV10 = z.BitVecVal(10, W)
    BV17 = z.BitVecVal(17, W)
    BV18 = z.BitVecVal(18, W)

    def bv(v):
        return z.BitVecVal(v, W)

    def var_sum(name):
        x = z.BitVec(name, W)
        s.add(z.ULE(x, BV18))
        return x

    def emit(row, prefix, lo_bit=False):
        """Carry-chain emission using Bool carries and If-MUX (NO multiplication!)."""
        c = z.BoolVal(lo_bit)
        digits = []
        carries = []
        for j, y in enumerate(row):
            # Exact carry law: f = (y >= 10) or (y == 9 and c)
            # Equivalently: s_val = y + If(c, 1, 0); f = UGE(s_val, 10); d = If(f, s_val - 10, s_val)
            # Notice: defining f and d DIRECTLY via expressions instead of fresh variables
            # lets Z3 simplify constants and propagate instantly!
            sv = y + z.If(c, BV1, BV0)
            f = z.UGE(sv, BV10)
            d = z.If(f, sv - BV10, sv)
            digits.append(d)
            carries.append(f)
            c = f
        return digits, carries

    def emit_rev(row, prefix, hi_bit=False):
        d_rev, c_rev = emit(row[::-1], prefix, hi_bit)
        return d_rev[::-1], c_rev[::-1]

    a0 = [BV17] + [var_sum(f"a0_{j}") for j in range(1, n)]
    if n >= 3:
        if front_phase is not None:
            tr = FRONT[front_phase]
            s.add(a0[1] == bv(tr[1]), a0[2] == bv(tr[2]))
        else:
            s.add(z.Or(*[z.And(a0[1] == bv(tr[1]), a0[2] == bv(tr[2])) for tr in FRONT]))

    # Note: introducing explicit intermediate row variables (constrained equal to computed row)
    # prevents exponential expression DAG blowup across 24 frames!
    rows = [a0]
    cur = a0
    for t in range(frames):
        h, target, bit = REQ[t % 8]
        mid_hi = bool(MID_HI[t % 8])
        N = len(cur)

        if use_port_x:
            xs = allowed_X(t)
            if len(xs) == 1:
                s.add(cur[-1] == bv(xs[0]))
            else:
                s.add(z.Or(*[cur[-1] == bv(x) for x in xs]))
        else:
            if h == 0:
                s.add(z.ULE(cur[-1], BV8))
            else:
                s.add(z.UGE(cur[-1], BV10))

        if front_phase is not None and N >= 3:
            tr = FRONT[(front_phase + 2 * t) % 4]
            s.add(cur[1] == bv(tr[1]), cur[2] == bv(tr[2]))

        # 1. First growth
        d_lo, _ = emit(cur, f"t{t}_g1f", False)
        d_hi, _ = emit_rev(cur, f"t{t}_g1b", False)
        exp_last = cur[-1] + BV10 if h == 0 else cur[-1] - BV10
        q_raw = [BV8] + [d_lo[j] + d_hi[j - 1] for j in range(1, N)] + [exp_last]
        q = [BV8] + [var_sum(f"q{t}_{j}") for j in range(1, N + 1)]
        for j in range(1, N + 1):
            s.add(q[j] == q_raw[j])

        # 2. First stay
        g1, _ = emit(q, f"t{t}_s1f", False)
        H1, _ = emit_rev(q, f"t{t}_s1b", bool(h))
        b_raw = [g1[j] + H1[j] for j in range(N + 1)]
        b = [BV17] + [var_sum(f"b{t}_{j}") for j in range(1, N + 1)]
        s.add(b_raw[0] == BV17)
        for j in range(1, N + 1):
            s.add(b[j] == b_raw[j])
        if front_phase is not None and N + 1 >= 3:
            tr_mid = FRONT[(front_phase + 2 * t + 1) % 4]
            s.add(b[1] == bv(tr_mid[1]), b[2] == bv(tr_mid[2]))

        # 3. Second growth
        d2_lo, f2 = emit(b, f"t{t}_g2f", False)
        d2_hi, b2 = emit_rev(b, f"t{t}_g2b", mid_hi)
        s.add(b[N] + z.If(f2[N], BV1, BV0) == bv(target) + z.If(b2[N], BV10, BV0))
        z_raw = [BV8] + [d2_lo[j] + d2_hi[j - 1] for j in range(1, N + 1)]
        z_row = [BV8] + [var_sum(f"z{t}_{j}") for j in range(1, N + 1)]
        for j in range(1, N + 1):
            s.add(z_row[j] == z_raw[j])

        # 4. Second stay
        g2, F2 = emit(z_row, f"t{t}_s2f", False)
        s.add(F2[N] == z.BoolVal(bool(bit)))
        H2, _ = emit_rev(z_row, f"t{t}_s2b", not bool(bit))
        nxt_raw = [g2[j] + H2[j] for j in range(N + 1)]
        nxt = [BV17] + [var_sum(f"r{t+1}_{j}") for j in range(1, N + 1)]
        s.add(nxt_raw[0] == BV17)
        for j in range(1, N + 1):
            s.add(nxt[j] == nxt_raw[j])

        rows.append(nxt)
        cur = nxt

    if require_return:
        blocks = I0 * (frames // 12)
        for j in range(n):
            s.add(cur[j] == a0[j])
        for j, val in enumerate(blocks):
            s.add(cur[n + j] == bv(val))
    else:
        if use_port_x:
            xs = allowed_X(frames)
            s.add(z.Or(*[cur[-1] == bv(x) for x in xs]))
        else:
            h_end = REQ[frames % 8][0]
            if h_end == 0:
                s.add(z.ULE(cur[-1], BV8))
            else:
                s.add(z.UGE(cur[-1], BV10))
    return s, a0, rows


def test_speed():
    # Benchmark n=10, 6 frames UNSAT across 4 front_phases
    t0 = time.time()
    for ph in range(4):
        s, _, _ = build_fast_model(10, 6, require_return=False, front_phase=ph, use_port_x=False, timeout_ms=20000)
        st = s.check()
        print(f"n=10 k=6 ph={ph} (no port_x): {st}", flush=True)
        assert st == z.unsat, f"Expected UNSAT, got {st}"
    print(f"n=10 k=6 ALL 4 phases UNSAT in {time.time()-t0:.2f}s!", flush=True)

    # Now test 24-frame return at n = 11, 12, 13, 14, 15, 16, 18, 20, 24!
    print("\n=== Testing 24-frame RETURN (b=1) with fast Bool-carry Z3 ===", flush=True)
    for n in [11, 12, 13, 14, 15, 16, 18, 20, 24]:
        for ph in range(4):
            t0 = time.time()
            s, a0, _ = build_fast_model(n, 24, require_return=True, front_phase=ph, use_port_x=True, timeout_ms=15000)
            st = s.check()
            dt = time.time() - t0
            print(f"RETURN24 n={n:2d} ph={ph}: {str(st):7s} [{dt:5.2f}s]", flush=True)
            if st == z.sat:
                m = s.model()
                a_val = [m.eval(x).as_long() for x in a0]
                print(f"!!! Z3 HIT !!! n={n} ph={ph} a={a_val}", flush=True)
                return


if __name__ == "__main__":
    test_speed()
