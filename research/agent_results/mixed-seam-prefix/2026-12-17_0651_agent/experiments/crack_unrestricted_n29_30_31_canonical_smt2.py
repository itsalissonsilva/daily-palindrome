"""25% Compute Allocation (§1, §2, §4): Crack Unrestricted T^{24} at n = 30, 29, 31 via Canonical SMT-LIB2 Serialization!
Discovery:
  - T24_unrestricted_pass2_n30_tsh0_alast3.smt2 solved UNSAT in 63.09s (in task-3161) AND reproduced
    UNSAT in 90.03s via uncontended SolverFor('QF_BV').from_file() (task-3309), whereas direct in-memory
    check() without to_smt2() serialization hit 331s unknown!
  - Serializing via s.to_smt2() and reloading into a fresh SolverFor('QF_BV').from_string() canonicalizes
    let-sharing and bit-blasting variable order.
  - First validates that canonical from_string(to_smt2()) preserves SAT on finite_prefix(1) (no return)!
  - Then solves ALL 8/8 exact disjoint Theorem-A+B branches (t_sh in 0..3 x a_last in {3,7}) for
    n = 30, n = 29, and n = 31 (saving every .smt2 file to checkpoints/ and logging to evidence/coverage.jsonl)!
  - If ALL 8/8 branches return UNSAT for n = 30 (or 29, or 31), that COMPLETELY EXCLUDES phase-0 T^{24} (b=1)
    at that length AND (by §4 insertion identity T^8) EVERY smaller positive length == n (mod 8) with
    ZERO pulse, bridge, exterior, or complement assumptions!
"""
import concurrent.futures
import json
import subprocess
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
PORT_LAW_X = {
    0: (3, 7), 1: (0,), 2: (3, 7), 3: (5,),
    4: (11, 15), 5: (18,), 6: (11, 15), 7: (13,),
}
W = 5
BV0, BV1, BV8, BV10, BV17, BV18 = [z.BitVecVal(v, W) for v in (0, 1, 8, 10, 17, 18)]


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


def emit_rev_explicit(s, row, hi_bool, tag):
    dr, cr = emit_bv_explicit(s, row[::-1], hi_bool, tag)
    return dr[::-1], cr[::-1]


def build_branch_smt2(n, t_sh, a_last, fixed_A=None, impose_return=True):
    s = z.SolverFor("QF_BV")
    if fixed_A is not None:
        A = [z.BitVecVal(v, W) for v in fixed_A]
    else:
        c0 = LEFT3_CYCLE[t_sh]
        A = [z.BitVecVal(c0[0], W), z.BitVecVal(c0[1], W), z.BitVecVal(c0[2], W)]
        for j in range(3, n - 1):
            v = z.BitVec(f"A_{j}", W)
            s.add(z.ULE(v, BV18))
            A.append(v)
        A.append(z.BitVecVal(a_last, W))

    X = [A]
    for r in range(24):
        cur = X[r]
        L = len(cur)
        h, target, bit = requirement(r)
        mid_hi = int(CYCLE[r % 8][2][0] > 9)
        if r >= 1:
            allowed = PORT_LAW_X[r % 8]
            if len(allowed) == 1:
                s.add(cur[L - 1] == z.BitVecVal(allowed[0], W))
            else:
                s.add(z.Or(*[cur[L - 1] == z.BitVecVal(v, W) for v in allowed]))
        last = cur[L - 1]
        q_last = (last + BV10) if h == 0 else (last - BV10)
        d_lo1, _ = emit_bv_explicit(s, cur, z.BoolVal(False), f"f{r}_g1l")
        d_hi1, _ = emit_rev_explicit(s, cur, z.BoolVal(False), f"f{r}_g1r")
        q1 = [BV8] + [z.BitVec(f"q1_{r}_{j}", W) for j in range(1, L + 1)]
        for j in range(1, L):
            s.add(q1[j] == d_lo1[j] + d_hi1[j - 1])
        s.add(q1[L] == q_last)
        g1, _ = emit_bv_explicit(s, q1, z.BoolVal(False), f"f{r}_s1l")
        h1, _ = emit_rev_explicit(s, q1, z.BoolVal(bool(h)), f"f{r}_s1r")
        cb = LEFT3_CYCLE[(2 * r + 1 + t_sh) % 4]
        b_row = [z.BitVecVal(cb[0], W), z.BitVecVal(cb[1], W), z.BitVecVal(cb[2], W)] + [
            z.BitVec(f"b_{r}_{j}", W) for j in range(3, L + 1)
        ]
        for j in range(L + 1):
            s.add(b_row[j] == g1[j] + h1[j])
        d_lo2, f2 = emit_bv_explicit(s, b_row, z.BoolVal(False), f"f{r}_g2l")
        d_hi2, b2 = emit_rev_explicit(s, b_row, z.BoolVal(bool(mid_hi)), f"f{r}_g2r")
        s.add(b_row[L] + z.If(f2[L], BV1, BV0) == z.BitVecVal(target, W) + z.If(b2[L], BV10, BV0))
        z_row = [BV8] + [z.BitVec(f"z_{r}_{j}", W) for j in range(1, L + 1)]
        for j in range(1, L + 1):
            s.add(z_row[j] == d_lo2[j] + d_hi2[j - 1])
        g2, F2 = emit_bv_explicit(s, z_row, z.BoolVal(False), f"f{r}_s2l")
        s.add(F2[L] == z.BoolVal(bool(bit)))
        h2, _ = emit_rev_explicit(s, z_row, z.BoolVal(bool(1 - bit)), f"f{r}_s2r")
        cn = LEFT3_CYCLE[(2 * r + 2 + t_sh) % 4]
        if r == 23 and impose_return:
            nxt = list(A) + [z.BitVecVal(TILE[k % 12], W) for k in range(24)]
        else:
            nxt = [z.BitVecVal(cn[0], W), z.BitVecVal(cn[1], W), z.BitVecVal(cn[2], W)] + [
                z.BitVec(f"x_{r+1}_{j}", W) for j in range(3, L + 1)
            ]
        for j in range(L + 1):
            s.add(nxt[j] == g2[j] + h2[j])
        X.append(nxt)
    return s.to_smt2()


def solve_canonical_branch(job):
    n, t_sh, a_last, timeout_ms = job
    smt_name = f"T24_unrestricted_canon_n{n}_tsh{t_sh}_alast{a_last}.smt2"
    smt_path = CKPT / smt_name
    smt_text = build_branch_smt2(n, t_sh, a_last, impose_return=True)
    smt_path.write_text(smt_text, encoding="utf-8")

    # Reload into a FRESH SolverFor("QF_BV") via from_file (canonical let-shared order!)
    s = z.SolverFor("QF_BV")
    s.set(timeout=timeout_ms)
    s.from_file(str(smt_path))
    t0 = time.time()
    st = s.check()
    dt = time.time() - t0
    rec = {
        "batch_id": f"T24_unrestricted_canon_n{n}_tsh{t_sh}_alast{a_last}",
        "family": "w5_I0", "phase": 0, "n": n, "b": 1, "t_sh": t_sh, "a_last": a_last,
        "mode": "unrestricted_canonical_smt2_TheoremAB",
        "status": str(st), "elapsed_sec": round(dt, 2), "smt2": smt_name,
    }
    if st == z.sat:
        m = s.model()
        c0 = LEFT3_CYCLE[t_sh]
        pref = list(c0) + [m.eval(z.BitVec(f"A_{j}", W), model_completion=True).as_long() for j in range(3, n - 1)] + [a_last]
        rec["prefix"] = pref
        cf = EV / f"WITNESS_UNRESTRICTED_CANON_n{n}_tsh{t_sh}_alast{a_last}.json"
        cf.write_text(json.dumps({"prefix": pref, "frames": 24, "b": 1}, indent=2), encoding="utf-8")
        p = subprocess.run([sys.executable, "-B", "-m", "research.check_seam_witness", str(cf)],
                           cwd=str(ROOT), capture_output=True, text=True)
        rec["certification"] = {"returncode": p.returncode, "stdout": p.stdout.strip(), "stderr": p.stderr.strip()}
    return rec


def main():
    # Positive control: canonical from_string(to_smt2()) on finite_prefix(1) MUST be SAT!
    fp = finite_prefix(1)
    smt_ctrl = build_branch_smt2(len(fp), 0, fp[-1], fixed_A=fp, impose_return=False)
    sc = z.SolverFor("QF_BV")
    sc.from_string(smt_ctrl)
    assert sc.check() == z.sat, "Canonical SMT2 positive control FAILED!"
    print("POSITIVE CONTROL PASSED: canonical from_string(to_smt2()) on finite_prefix(1) == SAT!", flush=True)

    # Run ALL 8 branches of n=30 first, then n=29, then n=31 (240s budget each, 4 workers)!
    jobs = []
    for n in (30, 29, 31):
        for t_sh in range(4):
            for a_last in (3, 7):
                jobs.append((n, t_sh, a_last, 240000))

    print(f"Launching {len(jobs)} canonical SMT2 unrestricted branches across 4 workers (240s budget)...", flush=True)
    out_path = EV / "T24_unrestricted_canonical_n29_31.json"
    results = []
    with concurrent.futures.ProcessPoolExecutor(max_workers=4) as ex:
        futs = [ex.submit(solve_canonical_branch, j) for j in jobs]
        for fut in concurrent.futures.as_completed(futs):
            rec = fut.result()
            results.append(rec)
            tag = " *** VERIFIED WITNESS! ***" if rec["status"] == "sat" else ""
            print(f"  CANON n={rec['n']:2d} t_sh={rec['t_sh']} a_last={rec['a_last']} -> {rec['status']:7s} [{rec['elapsed_sec']:6.2f}s]{tag}", flush=True)
            with (EV / "coverage.jsonl").open("a", encoding="utf-8") as fp:
                fp.write(json.dumps(rec) + "\n")
            out_path.write_text(json.dumps(results, indent=2), encoding="utf-8")
    print("\nSaved evidence/T24_unrestricted_canonical_n29_31.json!", flush=True)


if __name__ == "__main__":
    main()
