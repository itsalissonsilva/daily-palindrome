"""Exact Z3 QF_BV (5-bit) solver for mixed-seam survival and 24b-frame return.

Encodes exact `cap(a, t)` transitions using 5-bit unsigned arithmetic:
  - For growth on row `p` (entries 0..18) with incoming carries (lo_f, hi_b):
      f[j] in {0,1}, d_f[j] = p[j] + f_in - 10*f[j] in 0..9  (Wait: that's the emitted digit!)
    WAIT: verify exact relationship between `emit` and `codes`!
    In `exceptional_dynamics.py`:
      u_j = p_j + f_j - 10*b_j
      v_j = p_j + b_j - 10*f_j
      WAIT A SECOND! Look closely at `three_autonomous.py`!
      In `three_autonomous.py`:
        a = emit(row, f"a{i}")           # forward emit: a[j] = row[j] + f[j-1] - 10*f[j]
        b = emit(row[::-1], f"b{i}")[::-1] # backward emit: b[j] = row[j] + b[j+1] - 10*b[j]
        q = [k + l for k, l in zip(a, [1] + b[:-1])] # WAIT: check indexing!!
    LET'S CHECK `a` AND `b` vs `u` AND `v` CAREFULLY!
      In `codes(p)`:
        f_j = scan(p, lo)[j]: f_j = 1 iff p_j > 9 or (p_j == 9 and f_{j-1} == 1).
        b_j = scan(p[::-1], hi)[::-1][j]: b_j = 1 iff p_j > 9 or (p_j == 9 and b_{j+1} == 1).
      Notice:
        p_j + f_{j-1} - 10*f_j:
          if p_j < 9: f_j = 0, val = p_j + f_{j-1} in [0..9] (OK!)
          if p_j > 9: f_j = 1, val = p_j + f_{j-1} - 10 in [0..9] (OK!)
          if p_j == 9: f_j = f_{j-1}, val = 9 + f_{j-1} - 10*f_{j-1} = 9*(1 - f_{j-1}) in {0, 9} (OK!)
      AND what is q_j = u_{j-1} + v_j?!
        In actual decimal addition on a symmetric word P = (p_0, ..., p_{W-1}):
        - Forward digits of P + rev(P): d_lo[j] = p_j + f_{j-1} - 10*f_j (for j = 0..W-1), plus d_lo[W] = f_{W-1} = 1 (overflow digit!).
        - Since P is symmetric, the reversed digits are d_hi[j] = d_lo[W - 1 - j] = p_j + b_{j+1} - 10*b_j!
        - After growth (width W+1), opposite digit sum at index j (0..W) is:
          q_j = d_lo[j] + d_hi[j-1] (with d_hi[-1] = 1 for leading overflow digit)!
        WAIT: let's verify numerically that `d_lo[j] + d_hi[j-1]` equals `u_{j-1} + v_j` from `codes(p)`!!
        Wait: `u_{j-1} + v_j` = `(p_{j-1} + f_{j-1} - 10*b_{j-1}) + (p_j + b_j - 10*f_j)`
              = `(p_j + f_{j-1} - 10*f_j) + (p_{j-1} + b_j - 10*b_{j-1})`
              = `d_lo[j] + d_hi[j-1]`!!
        **BINGO!!** `u_{j-1} + v_j == d_lo[j] + d_hi[j-1]` IS AN EXACT ALGEBRAIC IDENTITY!!
        Let's ALSO check the two endpoints of `cap(a, t)`!
        1. First growth on `a` (length N):
           - `lo_f = 0`, `hi_b = 0` (wait: in `cap`, `codes(a)` has `lo=0, hi=0`! Wait: check `q[N] = exposed(a[N-1])`!).
           - `d_lo[0..N-1]` from `emit(a, lo=0)`.
           - `d_hi[0..N-1]` from `emit_rev(a, hi=0)`.
           - `q[0] = 8` (since `d_lo[0] = 17 + 0 - 10 = 7`, `pending = 1`, `7 + 1 = 8`).
           - For `j = 1..N-1`: `q[j] = d_lo[j] + d_hi[j-1]`.
           - For `j = N`: what is `exposed(a[N-1])`?
             In `cap`: `a[N-1] != 9` and `(a[N-1] > 9) == h`.
             If `a[N-1] < 9` (`h=0`): `exposed = a[N-1] + 10`, while `d_hi[N-1] = a[N-1] + 0 - 0 = a[N-1]`, so `exposed = d_hi[N-1] + 10`... wait: in the FULL word `a 9 c ...`, `p[N] = 9`, `f[N-1] = h`, `b[N+1] = 1 - h`:
             `d_lo[N] = 9 + h - 10*h = 9*(1-h)`. Wait: if `h=0`, `d_lo[N]=9` and `d_hi[N-1] = a[N-1] + b[N] = a[N-1] + 1` (because `b[N] = 1-h = 1`!), so `q[N] = 9 + a[N-1] + 1 = a[N-1] + 10`!
             WAIT A SECOND!! Notice `d_hi[N-1]` in the full word has `hi_b = 1 - h`, NOT `hi_b = 0`!
             WHY did `cap` use `codes(a, 0, 0)`?! Because `a[N-1] != 9`, so `b[N-1] = int(a[N-1] > 9)` regardless of `hi_b`, AND `v[N-1]` ONLY uses `b[N-1]`, NOT `b[N]`!!
             SO FOR `d_hi`: `d_hi[j] = a[j] + b[j+1] - 10*b[j]` DEPENDS on `b[N]` at `j = N-1` ONLY IF we use `d_hi[N-1]`!
             For `j = 1..N-1`, `q[j] = d_lo[j] + d_hi[j-1]` uses `d_hi[0..N-2]`, which ONLY depends on `b[0..N-1]` (NOT `b[N]`), and `b[N-1] = h` is fixed because `a[N-1] != 9`!
             And for `q[N]`: simply set `q[N] = a[N-1] + 10` (if `h=0`) or `a[N-1] - 10` (if `h=1`) directly!
        2. First stay on `q` (length N+1):
           - `lo = 0`, `hi = h`.
           - `g = emit(q, lo=0)` (length N+1)
           - `H = emit_rev(q, hi=h)` (length N+1)
           - `b[j] = g[j] + H[j]` for `j = 0..N`.
           - Require `b[0] == 17`!
        3. Second growth on `b` (length N+1):
           - `lo = 0`, `hi = mid_hi = int(CYCLE[t%8][2][0] > 9)`.
           - `d2_lo, f2 = emit(b, lo=0)`
           - `d2_hi, b2 = emit_rev(b, hi=mid_hi)`
           - Check `u2[N] == target`:
             Remember `u2[N] = b[N] + f2[N] - 10*b2[N]`.
             WAIT: `b2[N]` is the outgoing backward carry from `b[N]` with `hi = mid_hi`, and `f2[N]` is the outgoing forward carry from `b[N]`!
             Check: in `cap`: `u, v, _ = codes(b, 0, mid_hi)`, `u[-1] == target`, `z = [8] + [u[j] + v[j+1] for j in range(N)]`.
             And `u[j] + v[j+1] = d2_lo[j+1] + d2_hi[j]` for `j = 0..N-1`!
             WAIT: check `j = N-1`: `z[N] = u[N-1] + v[N] = d2_lo[N] + d2_hi[N-1]`.
             Does `d2_hi[N-1]` use `b2[N]`? YES (`b2[N]` is outgoing backward carry of `b[N]`, computed with `hi = mid_hi`!), which matches `codes(b, 0, mid_hi)` 100%!
             And `u2[N] = b[N] + f2[N] - 10*b2[N]` (note: `b[N] + f2[N] - 10*b2[N]` can be `-1` if `b[N]=9, f2[N]=0, b2[N]=1`, OR `target` is always in `{0, 1, 3, 6, 8, 9}` so `target >= 0`, meaning `b[N] + f2[N] == target + 10*b2[N]` avoids ANY negative wrap!).
        4. Second stay on `z` (length N+1):
           - `g2, F2 = emit(z, lo=0)`
           - Require `F2[N] == bit`! (`scan(z, 0)[-1] == bit`)
           - `H2, _ = emit_rev(z, hi=1 - bit)`
           - `nxt[j] = g2[j] + H2[j]` for `j = 0..N`.
           - Require `nxt[0] == 17`!

We will first UNIT-TEST our Z3 encoding on known trajectories (including the 373-digit control and exact `cap` steps) before trusting ANY UNSAT result!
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


def build_cap_model(n, frames, require_return=False, use_front=True, use_port_x=True,
                    front_phase=None, timeout_ms=60000):
    s = z.SolverFor("QF_BV")
    if timeout_ms:
        s.set(timeout=timeout_ms)

    W = 5  # 5-bit unsigned BitVecs (0..31); max intermediate sum = 19

    def bv(val):
        return z.BitVecVal(val, W)

    def var_sum(name):
        x = z.BitVec(name, W)
        s.add(z.ULE(x, 18))
        return x

    def var_bit(name):
        x = z.BitVec(name, W)
        s.add(z.ULE(x, 1))
        return x

    def emit(row, prefix, lo_val=0):
        c = bv(lo_val)
        digits = []
        carries = []
        for j, y in enumerate(row):
            f = var_bit(f"{prefix}_c{j}")
            d = y + c - bv(10) * f
            s.add(z.ULE(d, 9))
            digits.append(d)
            carries.append(f)
            c = f
        return digits, carries

    def emit_rev(row, prefix, hi_val=0):
        d_rev, c_rev = emit(row[::-1], prefix, hi_val)
        return d_rev[::-1], c_rev[::-1]

    # Initial prefix a[0..n-1]
    a0 = [bv(17)] + [var_sum(f"a0_{j}") for j in range(1, n)]
    if use_front and n >= 3:
        if front_phase is not None:
            tr = FRONT[front_phase]
            s.add(a0[1] == tr[1], a0[2] == tr[2])
        else:
            s.add(z.Or(*[z.And(a0[1] == tr[1], a0[2] == tr[2]) for tr in FRONT]))

    rows = [a0]
    cur = a0
    for t in range(frames):
        h, target, bit = REQ[t % 8]
        mid_hi = MID_HI[t % 8]
        N = len(cur)

        # Polarity of terminal sum cur[-1]
        if use_port_x:
            s.add(z.Or(*[cur[-1] == x for x in allowed_X(t)]))
        else:
            if h == 0:
                s.add(z.ULE(cur[-1], 8))
            else:
                s.add(z.UGE(cur[-1], 10))

        # If front_phase is known, pin outer triple at every frame!
        # Wait: 1 frame = 2 pairs, so front_phase advances by +2 mod 4 per frame!
        if use_front and front_phase is not None and N >= 3:
            tr = FRONT[(front_phase + 2 * t) % 4]
            s.add(cur[1] == tr[1], cur[2] == tr[2])

        # 1. First growth on cur
        d_lo, _ = emit(cur, f"t{t}_g1f", 0)
        d_hi, _ = emit_rev(cur, f"t{t}_g1b", 0)
        exp_last = cur[-1] + bv(10) if h == 0 else cur[-1] - bv(10)
        q = [bv(8)] + [d_lo[j] + d_hi[j - 1] for j in range(1, N)] + [exp_last]

        # 2. First stay on q (length N+1)
        g1, _ = emit(q, f"t{t}_s1f", 0)
        H1, _ = emit_rev(q, f"t{t}_s1b", h)
        b = [g1[j] + H1[j] for j in range(N + 1)]
        s.add(b[0] == 17)
        if use_front and front_phase is not None and N + 1 >= 3:
            tr_mid = FRONT[(front_phase + 2 * t + 1) % 4]
            s.add(b[1] == tr_mid[1], b[2] == tr_mid[2])

        # 3. Second growth on b (length N+1)
        d2_lo, f2 = emit(b, f"t{t}_g2f", 0)
        d2_hi, b2 = emit_rev(b, f"t{t}_g2b", mid_hi)
        # Check u2[N] == target: b[N] + f2[N] == target + 10*b2[N]
        s.add(b[N] + f2[N] == bv(target) + bv(10) * b2[N])
        z_row = [bv(8)] + [d2_lo[j] + d2_hi[j - 1] for j in range(1, N + 1)]

        # 4. Second stay on z_row (length N+1)
        g2, F2 = emit(z_row, f"t{t}_s2f", 0)
        s.add(F2[N] == bit)
        H2, _ = emit_rev(z_row, f"t{t}_s2b", 1 - bit)
        nxt = [g2[j] + H2[j] for j in range(N + 1)]
        s.add(nxt[0] == 17)

        rows.append(nxt)
        cur = nxt

    # Check end polarity (or allowed_X) at frame `frames`
    h_end, _, _ = REQ[frames % 8]
    if require_return:
        assert frames % 24 == 0
        blocks = I0 * (frames // 12)
        for j in range(n):
            s.add(cur[j] == a0[j])
        for j, val in enumerate(blocks):
            s.add(cur[n + j] == val)
    else:
        if use_port_x:
            s.add(z.Or(*[cur[-1] == x for x in allowed_X(frames)]))
        else:
            if h_end == 0:
                s.add(z.ULE(cur[-1], 8))
            else:
                s.add(z.UGE(cur[-1], 10))

    return s, a0, rows


def unit_test_encoding():
    """Verify Z3 encoding agrees 100% with exact cap() on both SAT and UNSAT cases."""
    # Test 1: n=10, 5 frames survival (no port_x) -> must be SAT and replay via cap()!
    s, a0, rows = build_cap_model(10, 5, require_return=False, use_front=True, use_port_x=False, timeout_ms=30000)
    st = s.check()
    assert st == z.sat, f"Expected SAT for n=10, 5 frames, got {st}"
    m = s.model()
    a_val = [m.eval(x).as_long() for x in a0]
    x = list(a_val)
    for t in range(5):
        x = cap(x, t)
        z_row = [m.eval(v).as_long() for v in rows[t + 1]]
        assert x == z_row, f"Row mismatch at t={t+1}: cap={x} vs z3={z_row}"
    print(f"Unit test 1 (n=10, 5 frames SAT + exact cap replay): PASS! a={a_val}")

    # Test 2: n=10, 6 frames survival (no port_x) -> must be UNSAT (matching pilot!)
    t0 = time.time()
    s2, _, _ = build_cap_model(10, 6, require_return=False, use_front=True, use_port_x=False, timeout_ms=30000)
    st2 = s2.check()
    dt = time.time() - t0
    assert st2 == z.unsat, f"Expected UNSAT for n=10, 6 frames, got {st2}"
    print(f"Unit test 2 (n=10, 6 frames UNSAT matching pilot): PASS in {dt:.3f}s!")

    # Test 3: Pin a0 to finite_prefix(1)[:...]? Even better: verify control prefix satisfies 12 frames!
    from research.mixed_seam import finite_prefix
    fp = finite_prefix(1)
    s3, a3, rows3 = build_cap_model(len(fp), 6, require_return=False, use_front=False, use_port_x=True, timeout_ms=30000)
    for j, val in enumerate(fp):
        s3.add(a3[j] == val)
    assert s3.check() == z.sat, "Control prefix failed Z3 encoding!"
    print("Unit test 3 (control prefix 6 frames with port_x): PASS!")


if __name__ == "__main__":
    unit_test_encoding()
    # Now sweep n=11..18 for max frame survival AND for 24-frame return!
    print("\n=== Sweeping survival depth at n = 10..16 ===")
    for n in range(10, 17):
        for k in (6, 8, 10, 12, 16, 24):
            t0 = time.time()
            s, a0, _ = build_cap_model(n, k, require_return=False, use_front=True, use_port_x=True, timeout_ms=15000)
            st = s.check()
            dt = time.time() - t0
            extra = ""
            if st == z.sat:
                m = s.model()
                extra = f" witness={[m.eval(x).as_long() for x in a0]}"
            print(f"SURVIVE n={n:2d} k={k:2d}: {str(st):7s} [{dt:6.2f}s]{extra}", flush=True)
            if st == z.unsat:
                break
