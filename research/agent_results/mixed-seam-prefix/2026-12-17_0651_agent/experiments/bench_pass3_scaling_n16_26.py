"""25% Compute Allocation (§1, §2, §4): Pass-3 Unrestricted T^{24} Scaling Benchmark (n = 16, 17, 18, 19, 20, 26)!
Tests pure inline emit (zero aux Bool/BitVec vars, DAG-shared, like leftstrip) + Theorem A2 (LeftCore[5])
+ Theorem B2 (RightDP[10] exact len1..len4) + Z3 parallel threads=2 vs threads=1 on:
  - n = 16, 17, 18 (known UNSAT by exact MITM!) -> measures exact Z3 runtime curve!
  - n = 19, 20 (OPEN unrestricted lengths! n=19 has 10.37B MITM pairs!)
  - n = 26 (first target length in n=26..33!)
First validates positive control (finite_prefix(1) -> SAT)!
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
EV = RUN / "evidence"
CKPT = RUN / "checkpoints"

TILE = [9] + list(W5_C0) + [9] + complement(W5_C0)
LEFT3_CYCLE = [
    [17, 13, 14],
    [17, 5, 0],
    [17, 6, 11],
    [17, 8, 17],
]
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

W = 5
BV0, BV1, BV8, BV10, BV18 = [z.BitVecVal(v, W) for v in (0, 1, 8, 10, 18)]


def emit_bool_inline(s, row, lo_bool, tag):
    """Inline digit expressions but introduce 1-bit carry Bools to prevent exponential AST blowup!"""
    c = lo_bool
    d_o, c_o = [], []
    for j, y in enumerate(row):
        sv = y + z.If(c, BV1, BV0)
        f = z.Bool(f"{tag}_c_{j}")
        s.add(f == z.UGE(sv, BV10))
        d_o.append(z.If(f, sv - BV10, sv))
        c_o.append(f)
        c = f
    return d_o, c_o


def emit_rev_bool_inline(s, row, hi_bool, tag):
    dr, cr = emit_bool_inline(s, row[::-1], hi_bool, tag)
    return dr[::-1], cr[::-1]


def add_tuple_domain(s, vars_list, tuples):
    if len(tuples) == 1:
        for v, val in zip(vars_list, tuples[0]):
            s.add(v == z.BitVecVal(val, W))
    else:
        s.add(z.Or(*[
            z.And(*[v == z.BitVecVal(val, W) for v, val in zip(vars_list, tup)])
            for tup in tuples
        ]))


def add_right_domain(s, cur, p):
    L = len(cur)
    rp = RIGHT_PROJ[p]
    if len(rp["len1"]) == 1:
        s.add(cur[L - 1] == z.BitVecVal(rp["len1"][0], W))
    else:
        s.add(z.Or(*[cur[L - 1] == z.BitVecVal(v, W) for v in rp["len1"]]))
    add_tuple_domain(s, [cur[L - 2], cur[L - 1]], rp["len2"])
    add_tuple_domain(s, [cur[L - 3], cur[L - 2], cur[L - 1]], rp["len3"])
    if len(rp["len4"]) <= 30:
        add_tuple_domain(s, [cur[L - 4], cur[L - 3], cur[L - 2], cur[L - 1]], rp["len4"])


def add_left_domain(s, row, st_idx):
    s.add(z.Or(*[row[3] == z.BitVecVal(v, W) for v in LEFT4_BY_STATE[st_idx]]))
    add_tuple_domain(s, [row[3], row[4]], LEFT5_BY_STATE[st_idx])


def build_solver(n, t_sh, suf3, fixed_A=None, impose_return=True, timeout_ms=90000, threads=2):
    s = z.SolverFor("QF_BV")
    s.set("timeout", timeout_ms)
    if threads > 1:
        s.set("threads", threads)

    if fixed_A is not None:
        A = [z.BitVecVal(v, W) for v in fixed_A]
    else:
        c0 = LEFT3_CYCLE[t_sh]
        A = [z.BitVecVal(c0[0], W), z.BitVecVal(c0[1], W), z.BitVecVal(c0[2], W)]
        for j in range(3, n - 3):
            v = z.BitVec(f"A_{j}", W)
            s.add(z.ULE(v, BV18))
            A.append(v)
        A.extend([z.BitVecVal(suf3[0], W), z.BitVecVal(suf3[1], W), z.BitVecVal(suf3[2], W)])
        add_left_domain(s, A, t_sh)
        c_n4 = sorted({t[0] for t in RIGHT_PROJ[0]["len4"] if tuple(t[1:]) == tuple(suf3)})
        s.add(z.Or(*[A[n - 4] == z.BitVecVal(v, W) for v in c_n4]))

    X = [A]
    for r in range(24):
        cur = X[r]
        L = len(cur)
        ph = r % 8
        h, target, bit = requirement(r)
        mid_hi = int(CYCLE[ph][2][0] > 9)
        if r >= 1:
            add_right_domain(s, cur, ph)

        last = cur[L - 1]
        q_last = (last + BV10) if h == 0 else (last - BV10)

        d_lo1, _ = emit_bool_inline(s, cur, z.BoolVal(False), f"f{r}_g1l")
        d_hi1, _ = emit_rev_bool_inline(s, cur, z.BoolVal(False), f"f{r}_g1r")
        q1 = [BV8] + [d_lo1[j] + d_hi1[j - 1] for j in range(1, L)] + [q_last]

        g1, _ = emit_bool_inline(s, q1, z.BoolVal(False), f"f{r}_s1l")
        h1, _ = emit_rev_bool_inline(s, q1, z.BoolVal(bool(h)), f"f{r}_s1r")
        b_st = (2 * r + 1 + t_sh) % 4
        cb = LEFT3_CYCLE[b_st]
        b_row = [z.BitVecVal(cb[0], W), z.BitVecVal(cb[1], W), z.BitVecVal(cb[2], W)] + [
            z.BitVec(f"b_{r}_{j}", W) for j in range(3, L + 1)
        ]
        for j in range(L + 1):
            s.add(b_row[j] == g1[j] + h1[j])
        add_left_domain(s, b_row, b_st)

        d_lo2, f2 = emit_bool_inline(s, b_row, z.BoolVal(False), f"f{r}_g2l")
        d_hi2, b2 = emit_rev_bool_inline(s, b_row, z.BoolVal(bool(mid_hi)), f"f{r}_g2r")
        s.add(b_row[L] + z.If(f2[L], BV1, BV0) == z.BitVecVal(target, W) + z.If(b2[L], BV10, BV0))

        z_row = [BV8] + [d_lo2[j] + d_hi2[j - 1] for j in range(1, L + 1)]
        g2, F2 = emit_bool_inline(s, z_row, z.BoolVal(False), f"f{r}_s2l")
        s.add(F2[L] == z.BoolVal(bool(bit)))
        h2, _ = emit_rev_bool_inline(s, z_row, z.BoolVal(bool(1 - bit)), f"f{r}_s2r")
        n_st = (2 * r + 2 + t_sh) % 4
        cn = LEFT3_CYCLE[n_st]
        if r == 23 and impose_return:
            nxt = list(A) + [z.BitVecVal(TILE[k % 12], W) for k in range(24)]
        else:
            nxt = [z.BitVecVal(cn[0], W), z.BitVecVal(cn[1], W), z.BitVecVal(cn[2], W)] + [
                z.BitVec(f"x_{r+1}_{j}", W) for j in range(3, L + 1)
            ]
            add_left_domain(s, nxt, n_st)
        for j in range(L + 1):
            s.add(nxt[j] == g2[j] + h2[j])
        X.append(nxt)
    return s, A


def main():
    fp = finite_prefix(1)
    sc, _ = build_solver(len(fp), L3_TO_IDX[tuple(fp[:3])], fp[-3:], fixed_A=fp, impose_return=False, timeout_ms=30000, threads=1)
    assert sc.check() == z.sat, "Positive control FAILED!"
    print("POSITIVE CONTROL PASSED (pure_inline + Theorem A2 + B2)!", flush=True)

    suf3 = RIGHT_PROJ[0]["len3"][0]  # [6, 4, 7]
    results = []
    for n in (12, 14, 16, 17, 18, 19, 20, 26):
        for thr in (1, 2):
            t0 = time.time()
            s, _ = build_solver(n, 0, suf3, timeout_ms=75000, threads=thr)
            t_build = time.time() - t0
            t1 = time.time()
            st = s.check()
            t_solve = time.time() - t1
            rec = {"n": n, "t_sh": 0, "suf3": suf3, "threads": thr, "status": str(st), "build_sec": round(t_build, 2), "solve_sec": round(t_solve, 2)}
            results.append(rec)
            print(f"  n={n:2d} thr={thr} -> {str(st):7s} [build={t_build:4.2f}s, solve={t_solve:6.2f}s]", flush=True)
            (EV / "pass3_scaling_n12_26.json").write_text(json.dumps(results, indent=2), encoding="utf-8")


if __name__ == "__main__":
    main()
