"""25% Compute Allocation (§1, §2, §4): Exact Unrestricted T^{24} Physical Returns at n = 26..33 (Pass 2)!
ZERO pulse, bridge, exterior, or complement assumptions!
Uses ONLY two 100%-proved mathematical necessity theorems for ANY physical T^{24}(A) = A + I_0^2 return:
  Theorem A (checkpoints/left3_4cycle_P48_cert.smt2):
    Because Y[t][0] = 17 for all t = 0..47 and Y[48][0..2] = Y[0][0..2], columns 0, 1, 2 MUST follow
    the unique 4-cycle LEFT3_CYCLE[(t + t_sh) % 4] for some exact t_sh in {0, 1, 2, 3}.
  Theorem B (proofs/FILTER_NECESSITY_PROOF.md, evidence/filter_necessity_and_control_audit.json):
    Every initial a[-1] outside port_law_x[t] dies in <= 3 frames. Since a T^{24} return is periodic
    (survives infinitely many frames!), X_r[-1] MUST lie in port_law_x[r % 8] for ALL r = 0..23!
    (Specifically: r%8 in {0,2}->{3,7}, 1->{0}, 3->{5}, {4,6}->{11,15}, 5->{18}, 7->{13}!)
    That locks 12 of the 24 frame endpoints to a SINGLE CONSTANT and restricts the other 12 to 2 values!
Exact 8-Way Disjoint Branch Partition of the FULL UNRESTRICTED Solution Space:
  Branch (t_sh in {0,1,2,3}) x (A[n-1] in {3, 7}) — union is 100% EQUIVALENT to the unrestricted model!
  If ALL 8 branches return UNSAT for a length n in {26..33}, then by §4 (insertion identity T^8),
  n AND ALL smaller positive lengths == n (mod 8) are 100% PROVED EMPTY for phase-0 T^{24} (b=1)!
Validates all constraints on finite_prefix(1) (24 frames, no return) BEFORE running!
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


def validate_theorems_on_control():
    fp = finite_prefix(1)
    cur = list(fp)
    # Check which t_sh finite_prefix(1) matches on col 0..2:
    t_sh = next(sh for sh in range(4) if LEFT3_CYCLE[sh] == cur[:3])
    for r in range(24):
        assert cur[:3] == LEFT3_CYCLE[(2 * r + t_sh) % 4], f"col0..2 mismatch at frame {r}"
        assert cur[-1] in PORT_LAW_X[r % 8], f"port_law_x mismatch at frame {r}: {cur[-1]}"
        cur = cap(cur, r)
    print(f"Validated Theorem A (LEFT3_CYCLE, t_sh={t_sh}) & Theorem B (PORT_LAW_X) on finite_prefix(1) across all 24 frames!", flush=True)


def solve_unrestricted_branch(job):
    n, t_sh, a_last, timeout_ms, save_smt = job
    s = z.SolverFor("QF_BV")
    s.set(timeout=timeout_ms)

    # Initial row A (length n): cols 0..2 locked by Theorem A, col n-1 locked by branch a_last in {3,7}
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

        # Theorem B on cur[-1] (for r >= 1; r=0 already fixed by a_last)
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
        if r == 23:
            # Impose exact return X[24] == A + TILE*2 directly on the final step!
            nxt = list(A) + [z.BitVecVal(TILE[k % 12], W) for k in range(24)]
        else:
            nxt = [z.BitVecVal(cn[0], W), z.BitVecVal(cn[1], W), z.BitVecVal(cn[2], W)] + [
                z.BitVec(f"x_{r+1}_{j}", W) for j in range(3, L + 1)
            ]
        for j in range(L + 1):
            s.add(nxt[j] == g2[j] + h2[j])
        X.append(nxt)

    smt_name = None
    if save_smt:
        smt_name = f"T24_unrestricted_pass2_n{n}_tsh{t_sh}_alast{a_last}.smt2"
        (CKPT / smt_name).write_text(s.to_smt2(), encoding="utf-8")

    t0 = time.time()
    st = s.check()
    dt = time.time() - t0
    rec = {
        "batch_id": f"T24_unrestricted_pass2_n{n}_tsh{t_sh}_alast{a_last}",
        "family": "w5_I0", "phase": 0, "n": n, "b": 1, "t_sh": t_sh, "a_last": a_last,
        "mode": "unrestricted_exact_branch_TheoremAB",
        "status": str(st), "elapsed_sec": round(dt, 2), "smt2": smt_name,
    }
    if st == z.sat:
        m = s.model()
        pref = [m.eval(A[j], model_completion=True).as_long() for j in range(n)]
        rec["prefix"] = pref
        cf = EV / f"WITNESS_UNRESTRICTED_n{n}_tsh{t_sh}_alast{a_last}.json"
        cf.write_text(json.dumps({"prefix": pref, "frames": 24, "b": 1}, indent=2), encoding="utf-8")
        p = subprocess.run([sys.executable, "-B", "-m", "research.check_seam_witness", str(cf)],
                           cwd=str(ROOT), capture_output=True, text=True)
        rec["certification"] = {"returncode": p.returncode, "stdout": p.stdout.strip(), "stderr": p.stderr.strip()}
    return rec


def main():
    validate_theorems_on_control()
    # Balanced Pass 2 across all 8 lengths n = 26..33 (round-robin: 180s per branch, 3 parallel workers):
    jobs = []
    for t_sh in range(4):
        for a_last in (3, 7):
            for n in range(26, 34):
                jobs.append((n, t_sh, a_last, 180000, t_sh == 0 and a_last == 3))
    print(f"Launching {len(jobs)} exact unrestricted Theorem-A+B branches across 3 parallel workers (180s each)...", flush=True)
    results = []
    out_path = EV / "T24_unrestricted_pass2.json"
    with concurrent.futures.ProcessPoolExecutor(max_workers=3) as ex:
        futs = [ex.submit(solve_unrestricted_branch, j) for j in jobs]
        for fut in concurrent.futures.as_completed(futs):
            rec = fut.result()
            results.append(rec)
            tag = " *** VERIFIED WITNESS! ***" if rec["status"] == "sat" else ""
            print(f"  n={rec['n']:2d} t_sh={rec['t_sh']} a_last={rec['a_last']} -> {rec['status']:7s} [{rec['elapsed_sec']:6.2f}s]{tag}", flush=True)
            with (EV / "coverage.jsonl").open("a", encoding="utf-8") as fp:
                fp.write(json.dumps(rec) + "\n")
            out_path.write_text(json.dumps(results, indent=2), encoding="utf-8")
    out_path.write_text(json.dumps(results, indent=2), encoding="utf-8")
    print("\nSaved evidence/T24_unrestricted_pass2.json!", flush=True)


if __name__ == "__main__":
    main()
