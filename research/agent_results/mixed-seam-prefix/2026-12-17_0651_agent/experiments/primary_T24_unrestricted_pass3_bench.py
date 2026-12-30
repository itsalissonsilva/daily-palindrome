"""25% Compute Allocation (§1, §2, §4): PASS 3 EXACT UNRESTRICTED T^{24} BENCHMARK & SOLVER!
ZERO pulse, bridge, exterior, or complement assumptions!
Uses ONLY 100%-proved mathematically lossless boundary theorems from checkpoints/exact_boundary_theorems.json:
  Theorem A2 (exact LeftCore[5], union of non-trivial SCCs of Y[t][0]=17):
    At EVERY half-step t = 0..47 (both X_r and b_r), Y[t][0..2] == LEFT3_CYCLE[(t + t_sh) % 4]
    AND (Y[t][3], Y[t][4]) is in the exact ~20-pair LeftCore[5] domain for that state!
  Theorem B2 (exact zero-assumption L=8 + lossless RightDP[10] projections):
    At EVERY frame r = 0..23:
      - r%8 in {0, 4}: X_r[-1] is CONSTANT (7 or 11!), X_r[-3:] in exact 4 triples, X_r[-4:] in exact 30 4-tuples!
      - r%8 in {3, 7}: X_r[-1] is CONSTANT (5 or 13!), X_r[-4:] in exact 8 4-tuples!
      - r%8 in {2, 6}: X_r[-3:] in exact 14 triples!
      - r%8 in {1, 5}: X_r[-1] is CONSTANT (0 or 18!), X_r[-3:] in exact 21 triples!
  Notice: A[-1] = 7 is 100% PROVED FORCED at L=8 with ZERO assumptions (last=3 dies in <= 7 frames!).
  Exact 16-way disjoint partition of FULL UNRESTRICTED space at length n:
    (t_sh in {0, 1, 2, 3}) x (A[-3:] in exact 4 triples of RightDP10[0])!

Step 1: Verify Theorem A2 & Theorem B2 on finite_prefix(1) across ALL 24 frames (both Python & Z3 SAT control!).
Step 2: Benchmark explicit vs inlined emit on n = 26 and n = 30 (4 branches, 60s budget) to pick fastest encoding!
"""
import concurrent.futures
import json
import subprocess
import sys
import time
from collections import defaultdict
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
W = 5
BV0, BV1, BV8, BV10, BV17, BV18 = [z.BitVecVal(v, W) for v in (0, 1, 8, 10, 17, 18)]

THM = json.loads((CKPT / "exact_boundary_theorems.json").read_text(encoding="utf-8"))
# Group LeftCore[5] by len-3 state index 0..3:
L3_TO_IDX = {tuple(c): i for i, c in enumerate(LEFT3_CYCLE)}
LEFT5_BY_STATE = {i: [] for i in range(4)}
LEFT4_BY_STATE = {i: set() for i in range(4)}
for row in THM["left5"]:
    idx = L3_TO_IDX[tuple(row[:3])]
    LEFT5_BY_STATE[idx].append((row[3], row[4]))
    LEFT4_BY_STATE[idx].add(row[3])
LEFT4_BY_STATE = {i: sorted(v) for i, v in LEFT4_BY_STATE.items()}

RIGHT_PROJ = {int(p): THM["rightProj"][str(p)] for p in range(8)}


def emit_bv_explicit(s, row, lo_bool, tag):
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


def emit_bv_inline(s, row, lo_bool, tag):
    """Inline digit expressions, introducing ONLY 1-bit carry Bools (eliminates 5-bit intermediate d_o vars!)."""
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


def emit_rev(emit_fn, s, row, hi_bool, tag):
    dr, cr = emit_fn(s, row[::-1], hi_bool, tag)
    return dr[::-1], cr[::-1]


def add_tuple_domain(s, vars_list, tuples):
    """Add exact membership constraint: tuple(vars_list) in tuples."""
    if len(tuples) == 1:
        for v, val in zip(vars_list, tuples[0]):
            s.add(v == z.BitVecVal(val, W))
    else:
        s.add(z.Or(*[
            z.And(*[v == z.BitVecVal(val, W) for v, val in zip(vars_list, tup)])
            for tup in tuples
        ]))


def add_right_domain(s, cur, p, use_len4=True):
    """Apply exact 100%-lossless Theorem B2 to the right end of cur at phase p."""
    L = len(cur)
    rp = RIGHT_PROJ[p]
    # 1. Last column (constant for p in {0,1,3,4,5,7}!)
    if len(rp["len1"]) == 1:
        s.add(cur[L - 1] == z.BitVecVal(rp["len1"][0], W))
    else:
        s.add(z.Or(*[cur[L - 1] == z.BitVecVal(v, W) for v in rp["len1"]]))
    # 2. Exact len-2 domain (2..7 pairs)
    add_tuple_domain(s, [cur[L - 2], cur[L - 1]], rp["len2"])
    # 3. Exact len-3 domain (4..21 triples)
    add_tuple_domain(s, [cur[L - 3], cur[L - 2], cur[L - 1]], rp["len3"])
    # 4. Exact len-4 domain for phases where len4 <= 30 (p in {0, 3, 4, 7}: only 8 or 30 tuples!)
    if use_len4 and len(rp["len4"]) <= 30:
        add_tuple_domain(s, [cur[L - 4], cur[L - 3], cur[L - 2], cur[L - 1]], rp["len4"])


def add_left_domain(s, row, st_idx):
    """Apply exact 100%-lossless Theorem A2 (LeftCore[5]) to row[3..4] given state st_idx."""
    # Single-col domain on row[3] for instant unit propagation
    s.add(z.Or(*[row[3] == z.BitVecVal(v, W) for v in LEFT4_BY_STATE[st_idx]]))
    # Exact pair domain on (row[3], row[4]) (~20 pairs)
    add_tuple_domain(s, [row[3], row[4]], LEFT5_BY_STATE[st_idx])


def build_pass3_solver(n, t_sh, suf3, inline_emit=True, use_len4=True, fixed_A=None, impose_return=True, timeout_ms=60000):
    emit_fn = emit_bv_inline if inline_emit else emit_bv_explicit
    s = z.SolverFor("QF_BV")
    if timeout_ms:
        s.set(timeout=timeout_ms)

    if fixed_A is not None:
        A = [z.BitVecVal(v, W) for v in fixed_A]
    else:
        c0 = LEFT3_CYCLE[t_sh]
        A = [z.BitVecVal(c0[0], W), z.BitVecVal(c0[1], W), z.BitVecVal(c0[2], W)]
        for j in range(3, n - 3):
            v = z.BitVec(f"A_{j}", W)
            s.add(z.ULE(v, BV18))
            A.append(v)
        # Lock last 3 columns to exact branch triple suf3 in RightDP10[0]["len3"]!
        A.extend([z.BitVecVal(suf3[0], W), z.BitVecVal(suf3[1], W), z.BitVecVal(suf3[2], W)])
        add_left_domain(s, A, t_sh)
        if use_len4:
            # Restrict A[n-4] to exact values compatible with suf3!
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
            add_right_domain(s, cur, ph, use_len4=use_len4)

        last = cur[L - 1]
        q_last = (last + BV10) if h == 0 else (last - BV10)

        d_lo1, _ = emit_fn(s, cur, z.BoolVal(False), f"f{r}_g1l")
        d_hi1, _ = emit_rev(emit_fn, s, cur, z.BoolVal(False), f"f{r}_g1r")
        if inline_emit:
            q1 = [BV8] + [d_lo1[j] + d_hi1[j - 1] for j in range(1, L)] + [q_last]
        else:
            q1 = [BV8] + [z.BitVec(f"q1_{r}_{j}", W) for j in range(1, L + 1)]
            for j in range(1, L):
                s.add(q1[j] == d_lo1[j] + d_hi1[j - 1])
            s.add(q1[L] == q_last)

        g1, _ = emit_fn(s, q1, z.BoolVal(False), f"f{r}_s1l")
        h1, _ = emit_rev(emit_fn, s, q1, z.BoolVal(bool(h)), f"f{r}_s1r")
        b_st = (2 * r + 1 + t_sh) % 4
        cb = LEFT3_CYCLE[b_st]
        b_row = [z.BitVecVal(cb[0], W), z.BitVecVal(cb[1], W), z.BitVecVal(cb[2], W)] + [
            z.BitVec(f"b_{r}_{j}", W) for j in range(3, L + 1)
        ]
        for j in range(L + 1):
            s.add(b_row[j] == g1[j] + h1[j])
        add_left_domain(s, b_row, b_st)

        d_lo2, f2 = emit_fn(s, b_row, z.BoolVal(False), f"f{r}_g2l")
        d_hi2, b2 = emit_rev(emit_fn, s, b_row, z.BoolVal(bool(mid_hi)), f"f{r}_g2r")
        s.add(b_row[L] + z.If(f2[L], BV1, BV0) == z.BitVecVal(target, W) + z.If(b2[L], BV10, BV0))

        if inline_emit:
            z_row = [BV8] + [d_lo2[j] + d_hi2[j - 1] for j in range(1, L + 1)]
        else:
            z_row = [BV8] + [z.BitVec(f"z_{r}_{j}", W) for j in range(1, L + 1)]
            for j in range(1, L + 1):
                s.add(z_row[j] == d_lo2[j] + d_hi2[j - 1])

        g2, F2 = emit_fn(s, z_row, z.BoolVal(False), f"f{r}_s2l")
        s.add(F2[L] == z.BoolVal(bool(bit)))
        h2, _ = emit_rev(emit_fn, s, z_row, z.BoolVal(bool(1 - bit)), f"f{r}_s2r")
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


def validate_control():
    fp = finite_prefix(1)
    t_sh = L3_TO_IDX[tuple(fp[:3])]
    cur = list(fp)
    for r in range(24):
        st = (2 * r + t_sh) % 4
        assert tuple(cur[:3]) == tuple(LEFT3_CYCLE[st])
        assert (cur[3], cur[4]) in LEFT5_BY_STATE[st], f"LeftCore[5] fail at r={r}: {cur[:5]}"
        rp = RIGHT_PROJ[r % 8]
        assert list(cur[-3:]) in rp["len3"], f"RightDP[10] len3 fail at r={r}: {cur[-3:]}"
        if len(rp["len4"]) <= 30:
            assert list(cur[-4:]) in rp["len4"], f"RightDP[10] len4 fail at r={r}: {cur[-4:]}"
        cur = cap(cur, r)
    # Also Z3 SAT control for BOTH inline=True and inline=False!
    for inl in (True, False):
        sc, _ = build_pass3_solver(len(fp), t_sh, fp[-3:], inline_emit=inl, use_len4=True, fixed_A=fp, impose_return=False, timeout_ms=30000)
        assert sc.check() == z.sat, f"Z3 SAT control failed for inline={inl}!"
    print(f"ALL POSITIVE CONTROLS PASSED on finite_prefix(1) (t_sh={t_sh}, suf3={fp[-3:]}) for inline=True & False!", flush=True)
    print(f"Exact 4 phase-0 len-3 suffixes: {RIGHT_PROJ[0]['len3']}", flush=True)


def run_job(args):
    n, t_sh, suf3, inline_emit, use_len4, timeout_ms = args
    s, A = build_pass3_solver(n, t_sh, suf3, inline_emit=inline_emit, use_len4=use_len4, timeout_ms=timeout_ms)
    t0 = time.time()
    st = s.check()
    dt = time.time() - t0
    rec = {
        "n": n, "t_sh": t_sh, "suf3": list(suf3), "inline": inline_emit, "len4": use_len4,
        "status": str(st), "sec": round(dt, 2),
    }
    if st == z.sat:
        m = s.model()
        pref = [m.eval(A[j], model_completion=True).as_long() for j in range(n)]
        rec["prefix"] = pref
        cf = EV / f"WITNESS_PASS3_n{n}_tsh{t_sh}_suf{''.join(map(str,suf3))}.json"
        cf.write_text(json.dumps({"prefix": pref, "frames": 24, "b": 1}, indent=2), encoding="utf-8")
        p = subprocess.run([sys.executable, "-B", "-m", "research.check_seam_witness", str(cf)],
                           cwd=str(ROOT), capture_output=True, text=True)
        rec["certification"] = {"returncode": p.returncode, "stdout": p.stdout.strip(), "stderr": p.stderr.strip()}
    return rec


def main():
    validate_control()
    suf3_list = RIGHT_PROJ[0]["len3"]
    # Quick head-to-head benchmark: inline=True vs inline=False on n=26 (t_sh=0, all 4 suf3, 45s each) + n=30 (t_sh=0, suf3[0..1], 45s each)
    jobs = []
    for inl in (True, False):
        for suf3 in suf3_list[:2]:
            jobs.append((26, 0, suf3, inl, True, 60000))
        jobs.append((30, 0, suf3_list[0], inl, True, 60000))
    print(f"\nBenchmarking {len(jobs)} Pass-3 Theorem-A2+B2 jobs (60s cap, 3 workers)...", flush=True)
    results = []
    with concurrent.futures.ProcessPoolExecutor(max_workers=3) as ex:
        for r in ex.map(run_job, jobs):
            results.append(r)
            print(f"  n={r['n']} t_sh={r['t_sh']} suf3={str(r['suf3']):12s} inline={str(r['inline']):5s} -> {r['status']:7s} [{r['sec']:6.2f}s]", flush=True)
    (EV / "pass3_unrestricted_bench.json").write_text(json.dumps(results, indent=2), encoding="utf-8")
    print("Saved evidence/pass3_unrestricted_bench.json!", flush=True)


if __name__ == "__main__":
    main()
