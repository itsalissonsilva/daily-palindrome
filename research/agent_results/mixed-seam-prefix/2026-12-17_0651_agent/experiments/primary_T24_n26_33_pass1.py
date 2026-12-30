"""REVISED ASSIGNMENT TOP PRIORITY (§1–§3 of EXHAUSTIVE_PREFIX_AGENT_BRIEF.md):
Exact Phase-Zero w5_I0 T^{24} (b=1) Physical Return Model at ALL EIGHT LENGTHS n = 26..33!

First Pass (§1):
  - Validate the exact 24-frame (48-pair, 96-addition) SMT QF_BV physical transition encoding
    against Python research.mixed_seam.cap on known finite traces (with final return disabled):
      (a) finite_prefix(1) truncated/exact 24-frame replay, and
      (b) saved n=17 frame-12 survivor (12 full frames exact match!).
  - For EACH length n in {26, 27, 28, 29, 30, 31, 32, 33}, build the exact physical T^{24} model
    with shared starting & ending variables (X_0 = A, X_{r+1} = T_r(X_r), X_{24} = A + I_0^2
    asserted BEFORE the first solver call!), and run:
      1. ONE isolated-pulse structured query:
         Odd pin 1 (pin_col = 1, m = n - 11, free cols = 15..22, wave tail A[m..n-1] = I_0[1..11],
         all 4 boundary bits (f_m, F_m, b_{m+1}, H_{m+1}) pinned at col m for all 48 pair times,
         and col m-1 locked to wave EXCEPT isolated lift 6 -> 15 at pair time 13, wave at 37!).
      2. ONE unrestricted physical query (ZERO pulse, pin, bridge, exterior, or complement
         assumptions — pure exact T^{24} return X_{24} = A + I_0^2!).
  - Save EVERY SMT-LIB2 formula to checkpoints/, record every status (including unknowns!) to
    evidence/T24_n26_33_pass1.json and evidence/coverage.jsonl.
  - If ANY query returns SAT, IMMEDIATELY save candidate_n{n}_{mode}.json and run
    research.check_seam_witness + independent decimal replay!
"""
import concurrent.futures
import json
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT / ".tmp" / "lyc48solver"))
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "research/agent_results/mixed-seam-prefix/2026-12-16_2117_agent/experiments"))

import z3 as z
from priority2_1104_intersect import wave_4bit_data
from research.mixed_seam import C0 as W5_C0, CYCLE, cap, finite_prefix, requirement, renewal
from research.self_similar_interior import complement
from research.check_seam_witness import verify as verify_witness

RUN = Path(__file__).resolve().parent.parent
EV = RUN / "evidence"
CKPT = RUN / "checkpoints"

I0 = [9] + list(W5_C0) + [9] + complement(W5_C0)
W = 5
BV0, BV1, BV8, BV9, BV10, BV17, BV18 = [z.BitVecVal(v, W) for v in (0, 1, 8, 9, 10, 17, 18)]


def emit_bv(s, prefix, row, lo_bool):
    """Explicit-variable carry scan (O(1) AST depth per column! Prevents exponential DAG blowup)."""
    c = lo_bool
    d_o, c_o = [], []
    for j, y in enumerate(row):
        sv = y + z.If(c, BV1, BV0)
        f = z.Bool(f"{prefix}_c_{j}")
        d = z.BitVec(f"{prefix}_d_{j}", W)
        s.add(f == z.UGE(sv, BV10))
        s.add(d == z.If(f, sv - BV10, sv))
        d_o.append(d)
        c_o.append(f)
        c = f
    return d_o, c_o


def emit_rev_bv(s, prefix, row, hi_bool):
    dr, cr = emit_bv(s, prefix, row[::-1], hi_bool)
    return dr[::-1], cr[::-1]


def build_exact_T24_physical_model(n, frames=24, impose_return=True, timeout_ms=90000, fixed_A=None):
    """Build exact physical T^frames constraint system (units-first, A_0 = 17, all guards!).
    Uses explicit Z3 variables at every half-step (X[r], q1, B[r], z_row) so AST depth is O(1)
    and SMT-LIB2 serialization + CDCL bit-blasting are linear in n * frames!
    """
    s = z.SolverFor("QF_BV")
    s.set(timeout=timeout_ms)

    if fixed_A is not None:
        assert len(fixed_A) == n and fixed_A[0] == 17
        A = [z.BitVecVal(v, W) for v in fixed_A]
    else:
        A = [BV17] + [z.BitVec(f"A_{j}", W) for j in range(1, n)]
        for j in range(1, n):
            s.add(z.ULE(A[j], BV18))

    X = [A]
    B = []
    pair_carries = []

    for r in range(frames):
        cur = X[r]
        L = len(cur)
        assert L == n + r
        h, target, bit = requirement(r)
        mid_hi = int(CYCLE[r % 8][2][0] > 9)

        # Guard 1: polarity at right end cur[L-1] (cannot be 9; (cur[L-1] > 9) == h)
        last = cur[L - 1]
        if h == 0:
            s.add(z.ULE(last, BV8))
            q_last = last + BV10
        else:
            s.add(z.UGE(last, BV10))
            s.add(z.ULE(last, BV18))
            q_last = last - BV10

        # Growth 1 (pair 2*r, growth step): codes(cur, lo=0, hi=0)
        d_lo1, f1 = emit_bv(s, f"r{r}_g1f", cur, z.BoolVal(False))
        d_hi1, b1 = emit_rev_bv(s, f"r{r}_g1b", cur, z.BoolVal(False))
        q1 = [BV8] + [z.BitVec(f"q1_{r}_{j}", W) for j in range(1, L + 1)]
        for j in range(1, L):
            s.add(q1[j] == d_lo1[j] + d_hi1[j - 1])
        s.add(q1[L] == q_last)

        # Stay 1 (pair 2*r, stay step): stay(q1, lo=0, hi=h)
        g1, F1 = emit_bv(s, f"r{r}_s1f", q1, z.BoolVal(False))
        h1, H1 = emit_rev_bv(s, f"r{r}_s1b", q1, z.BoolVal(bool(h)))
        b_row = [BV17] + [z.BitVec(f"B_{r}_{j}", W) for j in range(1, L + 1)]
        # Guard 2: second growth edge B[r][0] == 17
        s.add(g1[0] + h1[0] == BV17)
        for j in range(1, L + 1):
            s.add(b_row[j] == g1[j] + h1[j])
        B.append(b_row)
        pair_carries.append({"f": f1, "b": b1, "F": F1, "H": H1})

        # Growth 2 (pair 2*r+1, growth step): codes(b_row, lo=0, hi=mid_hi)
        d_lo2, f2 = emit_bv(s, f"r{r}_g2f", b_row, z.BoolVal(False))
        d_hi2, b2 = emit_rev_bv(s, f"r{r}_g2b", b_row, z.BoolVal(bool(mid_hi)))
        # Guard 3: central sum u2[L] == target
        s.add(b_row[L] + z.If(f2[L], BV1, BV0) == z.BitVecVal(target, W) + z.If(b2[L], BV10, BV0))
        z_row = [BV8] + [z.BitVec(f"z2_{r}_{j}", W) for j in range(1, L + 1)]
        for j in range(1, L + 1):
            s.add(z_row[j] == d_lo2[j] + d_hi2[j - 1])

        # Stay 2 (pair 2*r+1, stay step): stay(z_row, lo=0, hi=1-bit)
        g2, F2 = emit_bv(s, f"r{r}_s2f", z_row, z.BoolVal(False))
        # Guard 4: mixed closing stay scan(z_row, 0)[-1] == bit
        s.add(F2[L] == z.BoolVal(bool(bit)))
        h2, H2 = emit_rev_bv(s, f"r{r}_s2b", z_row, z.BoolVal(bool(1 - bit)))
        # Guard 5: closing edge nxt[0] == 17
        s.add(g2[0] + h2[0] == BV17)
        if impose_return and r == frames - 1:
            # Share starting A and exact appended I0^2 directly!
            nxt = list(A) + [z.BitVecVal(I0[k % 12], W) for k in range(frames)]
            for j in range(1, L + 1):
                s.add(g2[j] + h2[j] == nxt[j])
        else:
            nxt = [BV17] + [z.BitVec(f"X_{r+1}_{j}", W) for j in range(1, L + 1)]
            for j in range(1, L + 1):
                s.add(nxt[j] == g2[j] + h2[j])
        X.append(nxt)
        pair_carries.append({"f": f2, "b": b2, "F": F2, "H": H2})

    return s, X, B, pair_carries


def validate_encoding():
    """Validate transition encoding on known finite traces (final equality disabled!)."""
    print("=== VALIDATING EXACT T^{24} PHYSICAL TRANSITION ENCODING ===", flush=True)
    # Test 1: n=17 frame-12 survivor from Run 1 -> exact 12-frame match against Python cap!
    prev_json = ROOT / "research/agent_results/mixed-seam-prefix/2026-12-16_1710_agent/evidence/mitm_primary_n17_L11R10.json"
    a17 = json.loads(prev_json.read_text(encoding="utf-8"))["best_max_prefix"]
    py_trace = [list(a17)]
    cur = list(a17)
    for r in range(12):
        cur = cap(cur, r)
        py_trace.append(list(cur))

    s, X, B, _ = build_exact_T24_physical_model(17, frames=12, impose_return=False, timeout_ms=15000)
    for j in range(17):
        s.add(X[0][j] == z.BitVecVal(a17[j], W))
    assert s.check() == z.sat, "Validation failed: n=17 12-frame trace must be SAT!"
    m = s.model()
    for r in range(13):
        got = [m.eval(X[r][j], model_completion=True).as_long() for j in range(17 + r)]
        assert got == py_trace[r], f"Validation mismatch at frame {r}!"
    print("  Test 1 PASSED: 12-frame n=17 survivor matches Python mixed_seam.cap bit-for-bit!", flush=True)

    # Test 2: Verify frame 13 is UNSAT for a17 (matching Python cap failure inside frame 12!)
    s13, X13, _, _ = build_exact_T24_physical_model(17, frames=13, impose_return=False, timeout_ms=15000)
    for j in range(17):
        s13.add(X13[0][j] == z.BitVecVal(a17[j], W))
    assert s13.check() == z.unsat, "Validation failed: n=17 13-frame trace must be UNSAT!"
    print("  Test 2 PASSED: 13-frame n=17 trace is UNSAT (exact guard match)!", flush=True)

    # Test 3: finite_prefix(1) full 24-frame replay (impose_return=False, constant-folded A) matches Python cap at frame 24!
    fp = finite_prefix(1)
    py_fp24 = list(fp)
    for r in range(24):
        py_fp24 = cap(py_fp24, r)
    sfp, Xfp, Bfp, pcfp = build_exact_T24_physical_model(len(fp), frames=24, impose_return=False, timeout_ms=60000, fixed_A=fp)
    st_fp = sfp.check()
    assert st_fp == z.sat, f"Validation failed: finite_prefix(1) 24-frame replay got {st_fp}!"
    mfp = sfp.model()
    got_fp24 = [mfp.eval(Xfp[24][j], model_completion=True).as_long() for j in range(len(fp) + 24)]
    assert got_fp24 == py_fp24, "Validation mismatch on finite_prefix(1) frame 24!"
    # Also verify exact 4-bit wave pin alignment inside finite_prefix(1)'s exact I0 tail!
    hist, b_car, H_car, f_car, F_car, _ = wave_4bit_data(I0, 48)
    m_test = len(fp) - 11  # pin_col = 1!
    for t in range(48):
        r_t = t // 2
        row_t = Xfp[r_t] if (t % 2 == 0) else Bfp[r_t]
        val_m = mfp.eval(row_t[m_test], model_completion=True).as_long()
        assert val_m == hist[t][1], f"Pin col 1 value mismatch at t={t}: {val_m} vs {hist[t][1]}"
        # Check ALL FOUR boundary bits (f_m, F_m, b_{m+1}, H_{m+1})!
        fm_v = int(z.is_true(mfp.eval(pcfp[t]["f"][m_test], model_completion=True)))
        Fm_v = int(z.is_true(mfp.eval(pcfp[t]["F"][m_test], model_completion=True)))
        bm1_v = int(z.is_true(mfp.eval(pcfp[t]["b"][m_test + 1], model_completion=True)))
        Hm1_v = int(z.is_true(mfp.eval(pcfp[t]["H"][m_test + 1], model_completion=True)))
        assert (fm_v, Fm_v, bm1_v, Hm1_v) == (f_car[t][1], F_car[t][1], b_car[t][2], H_car[t][2]), (
            f"4-bit boundary mismatch at t={t}: {(fm_v, Fm_v, bm1_v, Hm1_v)} vs {(f_car[t][1], F_car[t][1], b_car[t][2], H_car[t][2])}"
        )
    print("  Test 3 PASSED: finite_prefix(1) 24-frame replay AND ALL 48x4 pinned boundary bits match 100%!", flush=True)
    # Test 4: Verify that imposing return on finite_prefix(1) IS UNSAT (since finite_prefix(1) mismatches at col 42)!
    sfp_ret, _, _, _ = build_exact_T24_physical_model(len(fp), frames=24, impose_return=True, timeout_ms=60000, fixed_A=fp)
    assert sfp_ret.check() == z.unsat, "finite_prefix(1) must NOT satisfy exact T^24 return!"
    print("  Test 4 PASSED: finite_prefix(1) with exact T^24 return imposed is UNSAT (matches control)!", flush=True)


def run_single_query(task):
    n, mode, timeout_ms = task
    hist, b_car, H_car, f_car, F_car, _ = wave_4bit_data(I0, 48)
    s, X, B, pc = build_exact_T24_physical_model(n, frames=24, impose_return=True, timeout_ms=timeout_ms)

    params = {"n": n, "mode": mode, "frames": 24, "b": 1, "phase": 0, "timeout_ms": timeout_ms}
    if mode == "iso_pin1_t13":
        m = n - 11  # pin_col = (m - n) % 12 = 1 (odd pin 1, literal t=13: 6->15, t=37: 12==wave)
        params.update({
            "pin_col_wave": 1, "pin_idx_m": m, "free_cols": m, "tail_wave_cols": 11,
            "neighbor_idx": m - 1, "deviation": "t=13: 6->15; t=37: wave(12); all other t: wave",
            "four_bits_pinned": True,
        })
        # Pin col m and all 4 boundary bits (f_m, F_m, b_{m+1}, H_{m+1}) across ALL 48 pair times!
        # Also pin wave tail A[m..n-1] = I_0[1..11] (implied by exact wave tail after pin m).
        for j in range(m, n):
            s.add(X[0][j] == z.BitVecVal(I0[(j - n) % 12], W))
        for t in range(48):
            r_t = t // 2
            row_t = X[r_t] if (t % 2 == 0) else B[r_t]
            s.add(row_t[m] == z.BitVecVal(hist[t][1], W))
            s.add(pc[t]["f"][m] == z.BoolVal(bool(f_car[t][1])))
            s.add(pc[t]["F"][m] == z.BoolVal(bool(F_car[t][1])))
            s.add(pc[t]["b"][m + 1] == z.BoolVal(bool(b_car[t][2])))
            s.add(pc[t]["H"][m + 1] == z.BoolVal(bool(H_car[t][2])))
            # Neighbor col m - 1 (wave col 0): isolated lift 6->15 at t=13, wave everywhere else!
            nb_val = 15 if t == 13 else hist[t][0]
            s.add(row_t[m - 1] == z.BitVecVal(nb_val, W))
    elif mode == "unrestricted":
        params.update({"assumptions": "NONE (pure physical T^24 return X_24 = A + I_0^2)"})
    else:
        raise ValueError(mode)

    smt_name = f"T24_n{n}_{mode}.smt2"
    (CKPT / smt_name).write_text(s.to_smt2(), encoding="utf-8")

    t0 = time.time()
    st = s.check()
    dt = time.time() - t0

    rec = {
        "batch_id": f"T24_pass1_n{n}_{mode}",
        "family": "w5_I0",
        "phase": 0,
        "n": n,
        "frames": 24,
        "b": 1,
        "mode": mode,
        "params": params,
        "smt2": smt_name,
        "status": str(st),
        "elapsed_sec": round(dt, 2),
    }

    if st == z.sat:
        mod = s.model()
        pref = [mod.eval(X[0][j], model_completion=True).as_long() for j in range(n)]
        rec["prefix"] = pref
        cand_path = EV / f"candidate_T24_n{n}_{mode}.json"
        cand_obj = {"prefix": pref, "frames": 24, "b": 1}
        cand_path.write_text(json.dumps(cand_obj, indent=2), encoding="utf-8")
        # IMMEDIATELY run official witness verifier!
        try:
            v_out = verify_witness(cand_obj)
            rec["verified_witness"] = v_out
            print(f"\n*** VERIFIED DECIMAL LYCHREL WITNESS FOUND! n={n} mode={mode} ***\n{json.dumps(v_out, indent=2)}", flush=True)
        except Exception as exc:
            rec["verify_error"] = str(exc)
            print(f"\n!!! SAT MODEL FAILED VERIFY: n={n} mode={mode} err={exc} pref={pref} !!!", flush=True)

    return rec


def main():
    validate_encoding()
    print("\n=== PASS 1: ALL 8 LENGTHS n = 26..33 (1 isolated-pulse + 1 unrestricted per length, 90s budget each) ===", flush=True)
    # Interleave isolated-pulse (40% priority) and unrestricted (25% priority) across all 8 lengths!
    tasks = []
    for n in range(26, 34):
        tasks.append((n, "iso_pin1_t13", 90000))
    for n in range(26, 34):
        tasks.append((n, "unrestricted", 90000))

    results = []
    # Run 4 parallel processes (leaves cores free for other jobs!)
    with concurrent.futures.ProcessPoolExecutor(max_workers=4) as ex:
        futs = [ex.submit(run_single_query, t) for t in tasks]
        for fut in concurrent.futures.as_completed(futs):
            rec = fut.result()
            results.append(rec)
            print(f"  [n={rec['n']} {rec['mode']:13s}] -> {rec['status']:7s} [{rec['elapsed_sec']:6.2f}s] ({rec['smt2']})", flush=True)
            with (EV / "coverage.jsonl").open("a", encoding="utf-8") as fp:
                fp.write(json.dumps(rec) + "\n")

    results.sort(key=lambda r: (r["mode"], r["n"]))
    (EV / "T24_n26_33_pass1.json").write_text(json.dumps(results, indent=2), encoding="utf-8")
    print("\n=== PASS 1 COMPLETE! Saved evidence/T24_n26_33_pass1.json ===", flush=True)


if __name__ == "__main__":
    main()
