"""15-Second Ablation on n = 12 (known UNSAT — maxF < 10!) to diagnose why Z3 timed out on n=12
in bench_pass3_scaling_n16_26.py and find the fastest encoding for unrestricted T^{24}!
Tests:
  1. Pure survival F=10 (no return, no A2/B2) at n=12
  2. Pure survival F=12 (no return, no A2/B2) at n=12
  3. Full F=24 return, Pass-2 style (explicit emit, PORT_LAW_X only, a_last=7) at n=12
  4. Full F=24 return, Pass-2 style + Theorem B2 (len3 only, no len4) at n=12
  5. Full F=24 return, Pass-2 style + Theorem A2 + B2 (len3 only) at n=12
  6. Full F=24 return, pure 1-step-per-row (explicit b_row AND x_row, emit_inline WITHOUT aux Bools on single half-step!) at n=12!
     WAIT A SECOND! Look at (6): in leftstrip, each half-step calls emit_inline on explicit BitVec rows (NO nested 2-step AST!)
     and took 0.1s at width 12!! Let's test explicit 48-half-step rows (X_r, Q_r, B_r, Z_r or X_r, B_r with 1-step emit_inline)!
"""
import json
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT / ".tmp" / "lyc48solver"))
sys.path.insert(0, str(ROOT))

import z3 as z
from research.mixed_seam import C0 as W5_C0, CYCLE, cap, finite_prefix, requirement
from research.self_similar_interior import complement

RUN = Path(__file__).resolve().parent.parent
CKPT = RUN / "checkpoints"

TILE = [9] + list(W5_C0) + [9] + complement(W5_C0)
LEFT3_CYCLE = [[17, 13, 14], [17, 5, 0], [17, 6, 11], [17, 8, 17]]
L3_TO_IDX = {tuple(c): i for i, c in enumerate(LEFT3_CYCLE)}
THM = json.loads((CKPT / "exact_boundary_theorems.json").read_text(encoding="utf-8"))
LEFT5_BY_STATE = {i: [] for i in range(4)}
LEFT4_BY_STATE = {i: set() for i in range(4)}
for row in THM["left5"]:
    idx = L3_TO_IDX[tuple(row[:3])]
    LEFT5_BY_STATE[idx].append((row[3], row[4]))
    LEFT4_BY_STATE[idx].add(row[3])
LEFT4_BY_STATE = {i: sorted(v) for i, v in LEFT4_BY_STATE.items()}
RIGHT_PROJ = {int(p): THM["rightProj"][str(p)] for p in range(8)}
PORT_LAW_X = {0: (7,), 1: (0,), 2: (3, 7), 3: (5,), 4: (11,), 5: (18,), 6: (11, 15), 7: (13,)}

W = 5
BV0, BV1, BV8, BV10, BV18 = [z.BitVecVal(v, W) for v in (0, 1, 8, 10, 18)]


def emit_inline_no_aux(row, lo_bool):
    c = lo_bool
    d_o, c_o = [], []
    for y in row:
        sv = y + z.If(c, BV1, BV0)
        f = z.UGE(sv, BV10)
        d_o.append(z.If(f, sv - BV10, sv))
        c_o.append(f)
        c = f
    return d_o, c_o


def emit_rev_no_aux(row, hi_bool):
    dr, cr = emit_inline_no_aux(row[::-1], hi_bool)
    return dr[::-1], cr[::-1]


def emit_explicit(s, row, lo_bool, tag):
    c = lo_bool
    d_o, c_o = [], []
    for j, y in enumerate(row):
        sv = y + z.If(c, BV1, BV0)
        f = z.Bool(f"{tag}_c_{j}")
        d = z.BitVec(f"{tag}_d_{j}", W)
        s.add(f == z.UGE(sv, BV10))
        s.add(d == z.If(f, sv - BV10, sv))
        d_o.append(d)
        c_o.append(f)
        c = f
    return d_o, c_o


def emit_rev_explicit(s, row, hi_bool, tag):
    dr, cr = emit_explicit(s, row[::-1], hi_bool, tag)
    return dr[::-1], cr[::-1]


def test_config(name, n=12, F=24, impose_return=True, style="halfstep_inline", use_A2=False, use_B2_len3=False, use_B2_len4=False, timeout_ms=25000):
    t0 = time.time()
    s = z.SolverFor("QF_BV")
    s.set("timeout", timeout_ms)
    t_sh = 0
    c0 = LEFT3_CYCLE[t_sh]
    suf3 = [6, 4, 7]
    A = [z.BitVecVal(c0[0], W), z.BitVecVal(c0[1], W), z.BitVecVal(c0[2], W)]
    for j in range(3, n - 3):
        v = z.BitVec(f"A_{j}", W)
        s.add(z.ULE(v, BV18))
        A.append(v)
    A.extend([z.BitVecVal(suf3[0], W), z.BitVecVal(suf3[1], W), z.BitVecVal(suf3[2], W)])

    X = [A]
    for r in range(F):
        cur = X[r]
        L = len(cur)
        ph = r % 8
        h, target, bit = requirement(r)
        mid_hi = int(CYCLE[ph][2][0] > 9)
        if r >= 1:
            rp = RIGHT_PROJ[ph]
            if len(rp["len1"]) == 1:
                s.add(cur[L - 1] == z.BitVecVal(rp["len1"][0], W))
            else:
                s.add(z.Or(*[cur[L - 1] == z.BitVecVal(v, W) for v in rp["len1"]]))
            if use_B2_len3:
                s.add(z.Or(*[z.And(cur[L - 3] == z.BitVecVal(a, W), cur[L - 2] == z.BitVecVal(b, W), cur[L - 1] == z.BitVecVal(c, W))
                             for (a, b, c) in rp["len3"]]))
            if use_B2_len4 and len(rp["len4"]) <= 30:
                s.add(z.Or(*[z.And(cur[L - 4] == z.BitVecVal(a, W), cur[L - 3] == z.BitVecVal(b, W),
                                   cur[L - 2] == z.BitVecVal(c, W), cur[L - 1] == z.BitVecVal(d, W))
                             for (a, b, c, d) in rp["len4"]]))
        last = cur[L - 1]
        q_last = (last + BV10) if h == 0 else (last - BV10)

        if style == "halfstep_inline":
            # Exact leftstrip style: 1 half-step inline into explicit q1, 1 half-step inline into explicit b_row, etc.!
            d_lo1, _ = emit_inline_no_aux(cur, z.BoolVal(False))
            d_hi1, _ = emit_rev_no_aux(cur, z.BoolVal(False))
            q1 = [BV8] + [z.BitVec(f"q1_{r}_{j}", W) for j in range(1, L)] + [q_last]
            for j in range(1, L):
                s.add(q1[j] == d_lo1[j] + d_hi1[j - 1])
            g1, _ = emit_inline_no_aux(q1, z.BoolVal(False))
            h1, _ = emit_rev_no_aux(q1, z.BoolVal(bool(h)))
            b_st = (2 * r + 1 + t_sh) % 4
            cb = LEFT3_CYCLE[b_st]
            b_row = [z.BitVecVal(cb[0], W), z.BitVecVal(cb[1], W), z.BitVecVal(cb[2], W)] + [
                z.BitVec(f"b_{r}_{j}", W) for j in range(3, L + 1)
            ]
            for j in range(L + 1):
                s.add(b_row[j] == g1[j] + h1[j])
            d_lo2, f2 = emit_inline_no_aux(b_row, z.BoolVal(False))
            d_hi2, b2 = emit_rev_no_aux(b_row, z.BoolVal(bool(mid_hi)))
            s.add(b_row[L] + z.If(f2[L], BV1, BV0) == z.BitVecVal(target, W) + z.If(b2[L], BV10, BV0))
            z_row = [BV8] + [z.BitVec(f"z_{r}_{j}", W) for j in range(1, L + 1)]
            for j in range(1, L + 1):
                s.add(z_row[j] == d_lo2[j] + d_hi2[j - 1])
            g2, F2 = emit_inline_no_aux(z_row, z.BoolVal(False))
            s.add(F2[L] == z.BoolVal(bool(bit)))
            h2, _ = emit_rev_no_aux(z_row, z.BoolVal(bool(1 - bit)))
        elif style == "explicit":
            d_lo1, _ = emit_explicit(s, cur, z.BoolVal(False), f"f{r}_g1l")
            d_hi1, _ = emit_rev_explicit(s, cur, z.BoolVal(False), f"f{r}_g1r")
            q1 = [BV8] + [z.BitVec(f"q1_{r}_{j}", W) for j in range(1, L + 1)]
            for j in range(1, L):
                s.add(q1[j] == d_lo1[j] + d_hi1[j - 1])
            s.add(q1[L] == q_last)
            g1, _ = emit_explicit(s, q1, z.BoolVal(False), f"f{r}_s1l")
            h1, _ = emit_rev_explicit(s, q1, z.BoolVal(bool(h)), f"f{r}_s1r")
            b_st = (2 * r + 1 + t_sh) % 4
            cb = LEFT3_CYCLE[b_st]
            b_row = [z.BitVecVal(cb[0], W), z.BitVecVal(cb[1], W), z.BitVecVal(cb[2], W)] + [
                z.BitVec(f"b_{r}_{j}", W) for j in range(3, L + 1)
            ]
            for j in range(L + 1):
                s.add(b_row[j] == g1[j] + h1[j])
            d_lo2, f2 = emit_explicit(s, b_row, z.BoolVal(False), f"f{r}_g2l")
            d_hi2, b2 = emit_rev_explicit(s, b_row, z.BoolVal(bool(mid_hi)), f"f{r}_g2r")
            s.add(b_row[L] + z.If(f2[L], BV1, BV0) == z.BitVecVal(target, W) + z.If(b2[L], BV10, BV0))
            z_row = [BV8] + [z.BitVec(f"z_{r}_{j}", W) for j in range(1, L + 1)]
            for j in range(1, L + 1):
                s.add(z_row[j] == d_lo2[j] + d_hi2[j - 1])
            g2, F2 = emit_explicit(s, z_row, z.BoolVal(False), f"f{r}_s2l")
            s.add(F2[L] == z.BoolVal(bool(bit)))
            h2, _ = emit_rev_explicit(s, z_row, z.BoolVal(bool(1 - bit)), f"f{r}_s2r")

        if use_A2:
            s.add(z.Or(*[z.And(b_row[3] == z.BitVecVal(v3, W), b_row[4] == z.BitVecVal(v4, W)) for (v3, v4) in LEFT5_BY_STATE[b_st]]))

        n_st = (2 * r + 2 + t_sh) % 4
        cn = LEFT3_CYCLE[n_st]
        if r == F - 1 and impose_return:
            nxt = list(A) + [z.BitVecVal(TILE[k % 12], W) for k in range(24)]
        else:
            nxt = [z.BitVecVal(cn[0], W), z.BitVecVal(cn[1], W), z.BitVecVal(cn[2], W)] + [
                z.BitVec(f"x_{r+1}_{j}", W) for j in range(3, L + 1)
            ]
            if use_A2:
                s.add(z.Or(*[z.And(nxt[3] == z.BitVecVal(v3, W), nxt[4] == z.BitVecVal(v4, W)) for (v3, v4) in LEFT5_BY_STATE[n_st]]))
        for j in range(L + 1):
            s.add(nxt[j] == g2[j] + h2[j])
        X.append(nxt)

    tb = time.time() - t0
    t1 = time.time()
    st = s.check()
    ts = time.time() - t1
    print(f"  {name:42s} -> {str(st):7s} [build={tb:4.2f}s, solve={ts:6.2f}s]", flush=True)


if __name__ == "__main__":
    test_config("1. n=12 F=8  survive-only (halfstep)", n=12, F=8,  impose_return=False, style="halfstep_inline")
    test_config("2. n=12 F=10 survive-only (halfstep)", n=12, F=10, impose_return=False, style="halfstep_inline")
    test_config("3. n=12 F=12 survive-only (halfstep)", n=12, F=12, impose_return=False, style="halfstep_inline")
    test_config("4. n=12 F=24 return (halfstep, no A2/B2)", n=12, F=24, impose_return=True, style="halfstep_inline")
    test_config("5. n=12 F=24 return (halfstep, A2+B2_3)",  n=12, F=24, impose_return=True, style="halfstep_inline", use_A2=True, use_B2_len3=True)
    test_config("6. n=12 F=24 return (explicit, no A2/B2)", n=12, F=24, impose_return=True, style="explicit")
    test_config("7. n=12 F=24 return (explicit, A2+B2_3)",  n=12, F=24, impose_return=True, style="explicit", use_A2=True, use_B2_len3=True)
    test_config("8. n=14 F=12 survive-only (halfstep+A2B2)", n=14, F=12, impose_return=False, style="halfstep_inline", use_A2=True, use_B2_len3=True)
    test_config("9. n=16 F=14 survive-only (halfstep+A2B2)", n=16, F=14, impose_return=False, style="halfstep_inline", use_A2=True, use_B2_len3=True)
