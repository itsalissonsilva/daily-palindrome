"""Inspect the exact +9 carry-absorption gauge defect in:
  1. w2_C33 (P = 12, pin = 0, t = 5: 6 -> 15 next to 12) at free = 8, 10, 12, 14, 16!
     Print the FULL (rows - wave) difference matrix of the SAT model so we see whether
     the defect is a bounded soliton, a growing cone, or eventually UNSAT!
  2. PRIMARY w5_I0 (P = 48, pin = 1, t = 13: 6 -> 15 next to 12) at free = 8, 9, 10!
     Pre-lock the 46 proven UNSAT slices AND print the full difference matrix at free = 8, 9!
     Also test free = 10 with BOTH cases (t=37 == wave vs t=37 == 3) and 180s timeout!
  3. L4_2_10 (P = 8, pin = 0) at free = 8, 10, 12, 14: print its difference matrix too!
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
from research.mixed_seam import C0 as W5_C0
from research.self_similar_interior import complement

EV = Path(__file__).resolve().parent.parent / "evidence"


def build_strip(tile, P_pairs, free_cols, j_pin_mod=0, timeout_ms=60000):
    L = len(tile)
    hist, b_car, H_car = ring_history_and_right_carries(tile, P_pairs)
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
        f_in = z.Bool(f"fin_{t}")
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

    # Positive control: true wave is SAT
    s.push()
    for t in range(P_pairs):
        for j in range(free_cols):
            s.add(rows[t][j] == z.BitVecVal(hist[t][col_mod[j]], W))
    assert s.check() == z.sat
    s.pop()
    return s, rows, hist, col_mod, j_test


def print_diff_matrix(name, m, rows, hist, col_mod, P, free_cols):
    print(f"  Diff matrix (val - wave) for {name} (cols 0..{free_cols-1}, pin={free_cols}):", flush=True)
    nz_per_col = [0] * free_cols
    mod9_nz = [0] * free_cols
    for t in range(P):
        diffs = []
        any_nz = False
        for j in range(free_cols):
            v = m[rows[t][j]].as_long()
            w = hist[t][col_mod[j]]
            d = v - w
            if d != 0:
                nz_per_col[j] += 1
                any_nz = True
                if d % 9 != 0:
                    mod9_nz[j] += 1
            diffs.append(f"{d:+3d}" if d != 0 else "  .")
        if any_nz:
            print(f"    t={t:2d}: " + " ".join(diffs), flush=True)
    print(f"    nonzero_count_per_col = {nz_per_col}", flush=True)
    print(f"    non_mod9_count_per_col= {mod9_nz}", flush=True)
    return nz_per_col, mod9_nz


def main():
    out = {}

    # 1. w2_C33 (P=12, pin=0, t=5: 6 -> 15)
    print("=== 1. w2_C33 (P=12, pin=0, t=5: 6 -> 15) ===", flush=True)
    w2_tile = [9, 3, 3, 9, 15, 15]
    w2_res = []
    for fr in (10, 12, 14, 16):
        s, rows, hist, col_mod, j_test = build_strip(w2_tile, 12, fr, j_pin_mod=0, timeout_ms=45000)
        jm = col_mod[j_test]
        # Lock 10 proven UNSAT slices (all except t=5, 11!)
        for t in range(12):
            if t not in (5, 11):
                s.add(rows[t][j_test] == z.BitVecVal(hist[t][jm], 5))
        s.add(rows[5][j_test] == z.BitVecVal(15, 5))
        t0 = time.time()
        st = s.check()
        dt = time.time() - t0
        print(f"  w2_C33 free={fr:2d}: {str(st):7s} [{dt:.2f}s]", flush=True)
        rec = {"free": fr, "status": str(st), "sec": round(dt, 2)}
        if st == z.sat and fr in (10, 14):
            nz, nm9 = print_diff_matrix(f"w2_C33_fr{fr}", s.model(), rows, hist, col_mod, 12, fr)
            rec["nz_per_col"] = nz
            rec["non_mod9_per_col"] = nm9
        w2_res.append(rec)
        if st != z.sat:
            break
    out["w2_C33"] = w2_res

    # 2. L4_2_10 (P=8, pin=0)
    print("\n=== 2. L4_2_10 (P=8, pin=0) ===", flush=True)
    l4_tile = [2, 10, 10, 2]
    l4_res = []
    for fr in (10, 12, 14, 16):
        s, rows, hist, col_mod, j_test = build_strip(l4_tile, 8, fr, j_pin_mod=0, timeout_ms=45000)
        jm = col_mod[j_test]
        s.add(z.Or(*[rows[t][j_test] != z.BitVecVal(hist[t][jm], 5) for t in range(8)]))
        t0 = time.time()
        st = s.check()
        dt = time.time() - t0
        print(f"  L4_2_10 free={fr:2d}: {str(st):7s} [{dt:.2f}s]", flush=True)
        rec = {"free": fr, "status": str(st), "sec": round(dt, 2)}
        if st == z.sat and fr in (10, 14):
            nz, nm9 = print_diff_matrix(f"L4_2_10_fr{fr}", s.model(), rows, hist, col_mod, 8, fr)
            rec["nz_per_col"] = nz
            rec["non_mod9_per_col"] = nm9
        l4_res.append(rec)
        if st != z.sat:
            break
    out["L4_2_10"] = l4_res

    # 3. PRIMARY w5_I0 (P=48, pin=1, t=13: 6 -> 15)
    print("\n=== 3. PRIMARY w5_I0 (P=48, pin=1, t=13: 6 -> 15) ===", flush=True)
    I0 = [9] + list(W5_C0) + [9] + complement(W5_C0)
    w5_res = []
    for fr in (8, 9):
        s, rows, hist, col_mod, j_test = build_strip(I0, 48, fr, j_pin_mod=1, timeout_ms=60000)
        jm = col_mod[j_test]
        for t in range(48):
            if t not in (13, 37):
                s.add(rows[t][j_test] == z.BitVecVal(hist[t][jm], 5))
        s.add(rows[13][j_test] == z.BitVecVal(15, 5))
        t0 = time.time()
        st = s.check()
        dt = time.time() - t0
        print(f"  w5_I0 pin=1 free={fr:2d}: {str(st):7s} [{dt:.2f}s] (pin at t=13 is {hist[13][1]})", flush=True)
        rec = {"free": fr, "status": str(st), "sec": round(dt, 2)}
        if st == z.sat:
            nz, nm9 = print_diff_matrix(f"w5_I0_pin1_fr{fr}", s.model(), rows, hist, col_mod, 48, fr)
            rec["nz_per_col"] = nz
            rec["non_mod9_per_col"] = nm9
        w5_res.append(rec)
    out["w5_I0_pin1"] = w5_res

    (EV / "plus9_defect_anatomy.json").write_text(json.dumps(out, indent=2))
    print("\nDONE! Saved evidence/plus9_defect_anatomy.json", flush=True)


if __name__ == "__main__":
    main()
