"""TURBO time-periodic strip rigidity test using:
  1. Single pinned column (c_match = 1) + exact right-boundary carries (b_tail[t], H_tail[t])
     from the infinite periodic wave W^inf! (Saves 3-5 full columns vs c_match=4..6!)
  2. Unit-clause mismatch `rows[t0][j_test] != hist[t0][j_test % L]` instead of a P-way Or
     (gives immediate CDCL unit propagation!).
  3. Tests:
       - Unit tests: D=(1,17,17,1) P=4, w2_C11 P=12 (must both be UNSAT!)
       - w2_C33 and w2_C1515 at P=12 (free=8, 10, 12, 14)
       - w2_C11 at P=24 (b=2!)
       - PRIMARY w5_I0 at P=48 (b=1!) across spatial phases & free=4..10!
"""
import json
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT / ".tmp" / "lyc48solver"))
sys.path.insert(0, str(ROOT))

import z3 as z
from research.exceptional_dynamics import scan
from research.mixed_seam import C0 as W5_C0
from research.self_similar_interior import complement, ring_pair

EV = Path(__file__).resolve().parent.parent / "evidence"


def cyclic_backward_scan(row):
    """100% exact cyclic backward scan on any ring `row` containing at least one non-9."""
    rev = row[::-1]
    assert any(x != 9 for x in rev), "all-9 ring"
    hi = scan(rev, 0)[-1]
    out = scan(rev, hi)[::-1]
    # Double check wrap-around consistency: hi must equal out[0]!
    assert hi == out[0], f"Wrap inconsistency: hi={hi} vs out[0]={out[0]}"
    return out


def ring_history_and_right_carries(tile, P_pairs):
    L = len(tile)
    p = list(tile)
    hist = []
    b_carries = []  # b_carries[t][j] = backward growth carry LEAVING column j leftward
    H_carries = []  # H_carries[t][j] = backward stay carry LEAVING column j leftward
    for _ in range(P_pairs):
        hist.append(list(p))
        b_carries.append(cyclic_backward_scan(p))
        q, nxt = ring_pair(p)
        H_carries.append(cyclic_backward_scan(q))
        p = nxt
    assert p == list(tile)
    return hist, b_carries, H_carries


def test_turbo_strip(name, tile, P_pairs, free_cols, j_pin_mod=0, unit_t0=None, timeout_ms=25000):
    """Strip has `free_cols` free columns (0..free_cols-1) + 1 pinned wave column (index free_cols)
    representing spatial column `j_pin_mod (mod L)` of the periodic wave W^inf.
    Incoming right carries into column `free_cols` are the exact wave carries from column `(j_pin_mod + 1) % L`!
    If `unit_t0` is an integer, enforce single unit clause `rows[unit_t0][free_cols-1] != wave`.
    If `unit_t0 is None`, enforce `Or_t (rows[t][free_cols-1] != wave)`.
    """
    L = len(tile)
    hist, b_car, H_car = ring_history_and_right_carries(tile, P_pairs)
    W_cols = free_cols + 1
    j_test = free_cols - 1
    # Spatial index of column j in the strip is `(j_pin_mod - (free_cols - j)) % L`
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
        f_in = z.Bool(f"fin_{t}")
        # Exact right incoming growth carry into pinned column from right_nbr_mod:
        b_in = z.BoolVal(bool(b_car[t][right_nbr_mod]))
        d_lo, _ = emit(p, f_in)
        d_hi, _ = emit_rev(p, b_in)
        pen = var_dig(f"pen_{t}")
        q_raw = [d_lo[0] + pen] + [d_lo[j] + d_hi[j - 1] for j in range(1, W_cols)]
        q = [var_sum(f"q_{t}_{j}") for j in range(W_cols)]
        for j in range(W_cols):
            s.add(q[j] == q_raw[j])

        F_in = z.Bool(f"Fin_{t}")
        H_in = z.BoolVal(bool(H_car[t][right_nbr_mod]))
        g, _ = emit(q, F_in)
        h_d, _ = emit_rev(q, H_in)
        for j in range(W_cols):
            s.add(g[j] + h_d[j] == p_nxt[j])

    # MANDATORY POSITIVE CONTROL: verify the true wave `hist` itself satisfies ALL strip equations!
    s.push()
    for t in range(P_pairs):
        for j in range(free_cols):
            s.add(rows[t][j] == z.BitVecVal(hist[t][col_mod[j]], W))
    assert s.check() == z.sat, f"ENCODING BUG: true wave UNSAT in {name} P={P_pairs} free={free_cols} pin={j_pin_mod}!"
    s.pop()

    jm = col_mod[j_test]
    if unit_t0 is not None:
        s.add(rows[unit_t0][j_test] != z.BitVecVal(hist[unit_t0][jm], W))
    else:
        s.add(z.Or(*[rows[t][j_test] != z.BitVecVal(hist[t][jm], W) for t in range(P_pairs)]))

    t0 = time.time()
    st = s.check()
    dt = time.time() - t0
    tag = f"t0={unit_t0}" if unit_t0 is not None else "any_t"
    print(f"TURBO {name:11s} P={P_pairs:2d} free={free_cols:2d} pin={j_pin_mod:2d} ({tag:5s}): {str(st):7s} [{dt:6.2f}s]", flush=True)
    return str(st), dt


def main():
    results = []
    # 1. Soundness & speedup unit tests
    print("=== 1. Unit tests (D=(1,17,17,1) P=4, w2_C11 P=12) ===", flush=True)
    for nm, tl, P, fr in [
        ("D_1_17_17_1", [1, 17, 17, 1], 4, 6),
        ("w2_C11", [9, 1, 1, 9, 17, 17], 12, 8),
    ]:
        st, dt = test_turbo_strip(nm, tl, P, fr, j_pin_mod=0, unit_t0=None, timeout_ms=20000)
        assert st == "unsat", f"Expected unsat for {nm}, got {st}"
        results.append({"name": nm, "P": P, "free": fr, "status": st, "sec": round(dt, 2)})

    # 2. Push w2_C33 (and w2_C1515, complement!) at P=12 to free=10, 12, 14, 16!
    print("\n=== 2. w2_C33 at P=12 (free=10, 12, 14, 16) ===", flush=True)
    for fr in (10, 12, 14, 16):
        st, dt = test_turbo_strip("w2_C33", [9, 3, 3, 9, 15, 15], 12, fr, j_pin_mod=0, unit_t0=None, timeout_ms=25000)
        results.append({"name": "w2_C33", "P": 12, "free": fr, "status": st, "sec": round(dt, 2)})
        if st in ("unsat", "unknown"):
            break

    # 3. Check w2_C11 at P=24 (b=2)!
    print("\n=== 3. w2_C11 at P=24 (b=2, free=6, 8, 10) ===", flush=True)
    for fr in (6, 8, 10):
        st, dt = test_turbo_strip("w2_C11_b2", [9, 1, 1, 9, 17, 17], 24, fr, j_pin_mod=0, unit_t0=0, timeout_ms=25000)
        results.append({"name": "w2_C11_b2", "P": 24, "free": fr, "unit_t0": 0, "status": st, "sec": round(dt, 2)})
        if st in ("unsat", "unknown"):
            break

    # 4. PRIMARY w5_I0 at P=48 (b=1)! Test unit_t0=0 across spatial phases j_pin_mod=0,1,2,3,4,5 and free=4..10!
    print("\n=== 4. PRIMARY w5_I0 at P=48 (b=1): unit-clause t0=0 across phases & free=4..10 ===", flush=True)
    I0 = [9] + list(W5_C0) + [9] + complement(W5_C0)
    # Note: j_pin_mod=0 means pinned column is index 0 (the seam 9!), so j_test is index 11 (= 7, right before seam 9!)
    for j_pin in (0, 1, 2):
        for fr in (5, 6, 7, 8, 9, 10):
            st, dt = test_turbo_strip("w5_I0", I0, 48, fr, j_pin_mod=j_pin, unit_t0=0, timeout_ms=45000)
            results.append({"name": "w5_I0", "P": 48, "free": fr, "j_pin": j_pin, "unit_t0": 0, "status": st, "sec": round(dt, 2)})
            if st == "unsat":
                print(f"  !!! BREAKTHROUGH: w5_I0 P=48 unit_t0=0 pin={j_pin} UNSAT AT free={fr} !!!", flush=True)
                break
            if st == "unknown":
                break

    (EV / "strip_rigidity_turbo.json").write_text(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
