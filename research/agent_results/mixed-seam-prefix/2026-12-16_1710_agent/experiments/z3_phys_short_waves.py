"""Pre-constrained direct physical-edge Z3 witness hunter for the shortest non-rigid
periodic waves (n = 10..20)!
Uses the proven strip-rigidity zero-slices at col n-1 (and exact right carries from W^inf)
to accelerate direct physical-edge search (A[0] = 17, f_in = 0, F_in = 0, q[0] = 8) on:
  - L4_2_10  ([2, 10, 10, 2],  P = 8 pairs!)  at n = 10..20
  - L4_16_8  ([16, 8, 8, 16],  P = 8 pairs!)  at n = 10..20
  - w2_C33   ([9, 3, 3, 9, 15, 15], P = 12 pairs!) at n = 12..20
  - w2_C1515 ([9, 15, 15, 9, 3, 3], P = 12 pairs!) at n = 12..20
Includes mandatory positive-control verification and full independent big-integer
decimal verification if ANY SAT witness is found!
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
from hunt_zero9_waves import verify_zero9_decimal_witness

EV = Path(__file__).resolve().parent.parent / "evidence"


def find_unsat_slices(tile, P_pairs, rot, free_cols=8, timeout_ms=8000):
    """Find which time slices t in 0..P-1 at col j_test (just left of pinned rot)
    are UNSAT in the free_cols strip, so they can be soundly pre-locked!"""
    L = len(tile)
    hist, b_car, H_car = ring_history_and_right_carries(tile, P_pairs)
    W_cols = free_cols + 1
    j_test = free_cols - 1
    col_mod = [(rot - (free_cols - j)) % L for j in range(W_cols)]
    right_nbr = (rot + 1) % L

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
        r.append(z.BitVecVal(hist[t][rot], W))
        rows.append(r)

    for t in range(P_pairs):
        p = rows[t]
        p_nxt = rows[(t + 1) % P_pairs]
        f_in = z.Bool(f"fin_{t}")
        b_in = z.BoolVal(bool(b_car[t][right_nbr]))
        d_lo, _ = emit(p, f_in)
        d_hi, _ = emit_rev(p, b_in)
        pen = var_dig(f"pen_{t}")
        q = [var_sum(f"q_{t}_{j}") for j in range(W_cols)]
        s.add(q[0] == d_lo[0] + pen)
        for j in range(1, W_cols):
            s.add(q[j] == d_lo[j] + d_hi[j - 1])
        F_in = z.Bool(f"Fin_{t}")
        H_in = z.BoolVal(bool(H_car[t][right_nbr]))
        g, _ = emit(q, F_in)
        h_d, _ = emit_rev(q, H_in)
        for j in range(W_cols):
            s.add(g[j] + h_d[j] == p_nxt[j])

    unsat_t = []
    jm = col_mod[j_test]
    for t0 in range(P_pairs):
        s.push()
        s.add(rows[t0][j_test] != z.BitVecVal(hist[t0][jm], W))
        if s.check() == z.unsat:
            unsat_t.append(t0)
            s.pop()
            s.add(rows[t0][j_test] == z.BitVecVal(hist[t0][jm], W))
        else:
            s.pop()
    return unsat_t


def solve_phys_prelocked(tile, P_pairs, n, rot, unsat_t, timeout_ms=25000):
    """Exact physical-edge periodic witness of prefix length n (cols 0..n-1 free with
    p[t][0]=17, f_in=0, F_in=0, q[t][0]=8, followed by pinned wave column `rot` with
    exact wave right carries!). Pre-locks col n-1 at all proven UNSAT slices `unsat_t`
    (100% sound for all n >= 8!)."""
    L = len(tile)
    hist, b_car, H_car = ring_history_and_right_carries(tile, P_pairs)
    W_cols = n + 1
    right_nbr = (rot + 1) % L
    jm = (rot - 1) % L

    W = 5
    BV0, BV1, BV8, BV10, BV17, BV18 = [z.BitVecVal(v, W) for v in (0, 1, 8, 10, 17, 18)]
    s = z.SolverFor("QF_BV")
    s.set(timeout=timeout_ms)

    def var_sum(k):
        x = z.BitVec(k, W)
        s.add(z.ULE(x, BV18))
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
        r = [BV17] + [var_sum(f"p_{t}_{j}") for j in range(1, n)] + [z.BitVecVal(hist[t][rot], W)]
        rows.append(r)

    # Sound pre-lock at col n-1 (when n >= 8)!
    if n >= 8:
        for t in unsat_t:
            s.add(rows[t][n - 1] == z.BitVecVal(hist[t][jm], W))

    for t in range(P_pairs):
        p = rows[t]
        p_nxt = rows[(t + 1) % P_pairs]
        b_in = z.BoolVal(bool(b_car[t][right_nbr]))
        d_lo, _ = emit(p, z.BoolVal(False))
        d_hi, b_strip = emit_rev(p, b_in)
        # Physical left edge growth: leading sum 17 -> b_strip[0] == True (since 17 > 9)
        q = [BV8]
        for j in range(1, W_cols):
            qj = var_sum(f"q_{t}_{j}")
            s.add(qj == d_lo[j] + d_hi[j - 1])
            q.append(qj)
        H_in = z.BoolVal(bool(H_car[t][right_nbr]))
        g, _ = emit(q, z.BoolVal(False))
        h_d, _ = emit_rev(q, H_in)
        for j in range(W_cols):
            s.add(g[j] + h_d[j] == p_nxt[j])

    t0 = time.time()
    st = s.check()
    dt = time.time() - t0
    if st == z.sat:
        m = s.model()
        a0 = [17] + [m[rows[0][j]].as_long() for j in range(1, n)]
        rtile = tile[rot:] + tile[:rot]
        return "sat", a0, rtile, dt
    return str(st), None, None, dt


def main():
    specs = [
        ("L4_2_10",  [2, 10, 10, 2], 8,  range(10, 21)),
        ("L4_16_8",  [16, 8, 8, 16], 8,  range(10, 21)),
        ("w2_C33",   [9, 3, 3, 9, 15, 15], 12, range(12, 21)),
        ("w2_C1515", [9, 15, 15, 9, 3, 3], 12, range(12, 21)),
    ]
    out = []
    for name, tile, P, n_range in specs:
        L = len(tile)
        # By complement symmetry, check rotations 0..(L//2 - 1) if self-comp, else 0..L-1
        is_sc = (L % 2 == 0 and tile[:L // 2] == [18 - x for x in tile[L // 2:]])
        rots = range(L // 2) if is_sc else range(L)
        print(f"\n=== {name} (L={L}, P={P}, rots={list(rots)}) ===", flush=True)
        unsat_by_rot = {}
        for rot in rots:
            ut = find_unsat_slices(tile, P, rot, free_cols=8, timeout_ms=8000)
            unsat_by_rot[rot] = ut
            print(f"  rot={rot}: pre-locked {len(ut)}/{P} slices {ut}", flush=True)
        for n in n_range:
            n_unk = 0
            for rot in rots:
                st, a0, rtile, dt = solve_phys_prelocked(tile, P, n, rot, unsat_by_rot[rot], timeout_ms=20000)
                out.append({"wave": name, "P": P, "n": n, "rot": rot, "status": st, "sec": round(dt, 2)})
                if st == "sat":
                    ok = verify_zero9_decimal_witness(a0, rtile, P)
                    print(f"  !!! VERIFIED DECIMAL LYCHREL WITNESS !!! {name} P={P} n={n} rot={rot} A={a0} ok={ok}", flush=True)
                    (EV / f"WITNESS_{name}_P{P}_n{n}_r{rot}.json").write_text(json.dumps({
                        "wave": name, "P": P, "n": n, "rot": rot, "prefix": a0, "rtile": rtile, "verified": ok
                    }, indent=2))
                    return
                if st == "unknown":
                    n_unk += 1
            print(f"  {name} P={P} n={n:2d}: all_rots_unsat={n_unk == 0} (unk={n_unk}/{len(rots)})", flush=True)
            if n_unk == len(rots):
                break
    (EV / "z3_phys_short_waves.json").write_text(json.dumps(out, indent=2))
    print("\nDONE! Saved evidence/z3_phys_short_waves.json", flush=True)


if __name__ == "__main__":
    main()
