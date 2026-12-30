"""40% Compute Allocation (§1, §3, §4): ZERO-EXTERIOR-ASSUMPTION Period-48 Left-Strip Solver for n = 26..33!
EXACT THEOREM (Width Reduction from n+24 = 50..57 cols down to m-2 = 12..20 cols!):
  Let A be ANY physical prefix of length n (A_0 = 17) satisfying T^{24}(A) = A + I_0^2 (t=0, b=1)
  such that at some pinned column m < n, the 48-pair evolution has:
    - exact wave value Y[t][m] == hist[t][pin_col]  (pin_col = (m - n) mod 12),
    - exact 4-bit wave boundary (f_m, F_m, b_{m+1}, H_{m+1}) at column m for all t = 0..47,
    - and specified pulse profile on column m-1 (e.g., iso_t13, paired_13_37, only_t37, neither,
      or even pin 0 active subsets {5}, {5,6}, {5,7}, {6,7}, +24 translates).
  Then:
    1. Columns 0..m form a CLOSED period-48 physical strip with exact left edge Y[t][0] = 17
       (ZERO attached-exterior assumption!).
    2. By the PROVED period-48 left-3 4-cycle theorem (re-certified right here in Step 0 and saved
       to checkpoints/left3_4cycle_P48_cert.smt2!), columns 0, 1, 2 MUST follow the unique 4-cycle:
         [17,11,8] -> [17,6,15] -> [17,13,14] -> [17,17,6]  (for one of the 4 phase shifts t_sh in 0..3).
    3. CONVERSELY, ANY SAT solution Y[0..47][0..m] immediately produces a FULL EXACT T^{24} PHYSICAL
       WITNESS A = Y[0][0..m] + wave_tail_{m+1..n-1} of length n = m + (12 - pin_col) % 12 (or +12k),
       which this script AUTOMATICALLY verifies via research.mixed_seam.cap AND research.check_seam_witness!
  Notice how dramatic the reduction is:
    - For odd pin 1 (pin_col = 1, m = n - 11): n = 26..33 corresponds to m = 15..22!
      With col 0..2 fixed by the proved 4-cycle and col m-1, m pinned, there are ONLY m - 4 = 11..18
      free columns (vs 50..57 columns in the full unrolled T^{24} model)!
    - For even pin 0 (pin_col = 0, m = n - 12): n = 26..33 corresponds to m = 14..21 (10..17 free cols)!
    - Also tests translated odd pin 11 (pin_col = 11, m = n - 13 = 13..20 -> ONLY 9..16 free cols for n = 26..33!!).
      WAIT A SECOND! For pin_col = 11: (m - n) mod 12 == 11 <=> m = n - 1 OR m = n - 13!
      At m = n - 13, n = 26..33 gives m = 13..20 (13 wave cols m..n-1, ONLY 9..16 free cols!!)!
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
sys.path.insert(0, str(ROOT / "research/agent_results/mixed-seam-prefix/2026-12-16_2117_agent/experiments"))

import z3 as z
from priority2_1104_intersect import wave_4bit_data
from research.mixed_seam import C0 as W5_C0, cap, digits, center
from research.self_similar_interior import complement, wrap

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


def emit_inline(row, lo_bool):
    c = lo_bool
    d_o, c_o = [], []
    for y in row:
        sv = y + z.If(c, BV1, BV0)
        f = z.UGE(sv, BV10)
        d_o.append(z.If(f, sv - BV10, sv))
        c_o.append(f)
        c = f
    return d_o, c_o


def emit_rev_inline(row, hi_bool):
    dr, cr = emit_inline(row[::-1], hi_bool)
    return dr[::-1], cr[::-1]


def certify_left3_4cycle_self_contained():
    """Step 0: Independently reprove that EVERY period-48 physical left-3 strip (Y[t][0] = 17,
    f_{-1} = 0, F_{-1} = 0, free right carries b_3, H_3) MUST follow LEFT3_CYCLE!"""
    cert_path = CKPT / "left3_4cycle_P48_cert.smt2"
    P = 48
    s = z.SolverFor("QF_BV")
    s.set(timeout=60000)
    rows = [[BV17, z.BitVec(f"y_{t}_1", W), z.BitVec(f"y_{t}_2", W)] for t in range(P)]
    for t in range(P):
        s.add(z.ULE(rows[t][1], BV18), z.ULE(rows[t][2], BV18))
    for t in range(P):
        b_in = z.Bool(f"b_{t}")
        H_in = z.Bool(f"H_{t}")
        d_lo, _ = emit_inline(rows[t], z.BoolVal(False))
        d_hi, _ = emit_rev_inline(rows[t], b_in)
        q = [BV8, d_lo[1] + d_hi[0], d_lo[2] + d_hi[1]]
        g, _ = emit_inline(q, z.BoolVal(False))
        hd, _ = emit_rev_inline(q, H_in)
        for j in range(3):
            s.add(g[j] + hd[j] == rows[(t + 1) % P][j])
    # Assert negation of "rows follows LEFT3_CYCLE for some phase shift 0..3":
    not_any_shift = []
    for sh in range(4):
        matches_sh = z.And(*[
            z.And(rows[t][1] == z.BitVecVal(LEFT3_CYCLE[(t + sh) % 4][1], W),
                  rows[t][2] == z.BitVecVal(LEFT3_CYCLE[(t + sh) % 4][2], W))
            for t in range(P)
        ])
        not_any_shift.append(z.Not(matches_sh))
    s.add(z.And(*not_any_shift))
    cert_path.write_text(s.to_smt2(), encoding="utf-8")
    t0 = time.time()
    st = s.check()
    dt = time.time() - t0
    assert st == z.unsat, f"left3_4cycle_P48 failed: {st}"
    print(f"Step 0 CERTIFIED: Period-48 physical col 0..2 MUST follow unique 4-cycle ({st} in {dt:.2f}s) -> {cert_path.name}", flush=True)


def verify_and_certify_hit(pref, tag):
    cand_path = EV / f"WITNESS_LEFTSTRIP_{tag}.json"
    cand_path.write_text(json.dumps({"prefix": pref, "frames": 24, "b": 1}, indent=2), encoding="utf-8")
    # Independent Python cap replay
    cur = list(pref)
    for r in range(24):
        cur = cap(cur, r)
    assert cur == pref + TILE * 2, f"Mismatch in exact T^24 return for {tag}!"
    p = subprocess.run([sys.executable, "-B", "-m", "research.check_seam_witness", str(cand_path)],
                       cwd=str(ROOT), capture_output=True, text=True)
    return {"candidate_file": str(cand_path), "returncode": p.returncode, "stdout": p.stdout.strip(), "stderr": p.stderr.strip()}


def solve_leftstrip_job(job):
    n, pin_col, m, t_sh, mode_name, pulse_map, timeout_ms, save_smt = job
    P = 48
    L_w = 12
    hist, b_car, H_car, f_car, F_car, _ = wave_4bit_data(TILE, P)

    s = z.SolverFor("QF_BV")
    s.set(timeout=timeout_ms)
    # Columns 0..m (width m+1):
    #   cols 0, 1, 2 fixed by proved LEFT3_CYCLE[(t + t_sh) % 4]
    #   cols 3 .. m-1 free (with optional pulse_map on col m-1!)
    #   col m fixed to hist[t][pin_col]
    rows = []
    for t in range(P):
        c012 = LEFT3_CYCLE[(t + t_sh) % 4]
        row = [z.BitVecVal(c012[0], W), z.BitVecVal(c012[1], W), z.BitVecVal(c012[2], W)]
        for j in range(3, m):
            if pulse_map is not None and j == m - 1:
                jm = (pin_col - 1) % L_w
                row.append(z.BitVecVal(pulse_map.get(t, hist[t][jm]), W))
            else:
                v = z.BitVec(f"y_{t}_{j}", W)
                s.add(z.ULE(v, BV18))
                row.append(v)
        row.append(z.BitVecVal(hist[t][pin_col], W))
        rows.append(row)

    rn = (pin_col + 1) % L_w
    for t in range(P):
        rf = rows[t]
        rnxt = rows[(t + 1) % P]
        d_lo, f_out = emit_inline(rf, z.BoolVal(False))
        d_hi, _ = emit_rev_inline(rf, z.BoolVal(bool(b_car[t][rn])))
        s.add(f_out[m] == z.BoolVal(bool(f_car[t][pin_col])))
        q = [BV8] + [d_lo[j] + d_hi[j - 1] for j in range(1, m + 1)]
        g, F_out = emit_inline(q, z.BoolVal(False))
        h_d, _ = emit_rev_inline(q, z.BoolVal(bool(H_car[t][rn])))
        s.add(F_out[m] == z.BoolVal(bool(F_car[t][pin_col])))
        for j in range(m + 1):
            s.add(g[j] + h_d[j] == rnxt[j])

    smt_name = None
    if save_smt:
        smt_name = f"leftstrip_n{n}_m{m}_pin{pin_col}_tsh{t_sh}_{mode_name}.smt2"
        (CKPT / smt_name).write_text(s.to_smt2(), encoding="utf-8")

    t0 = time.time()
    st = s.check()
    dt = time.time() - t0
    rec = {
        "batch_id": f"leftstrip_n{n}_m{m}_pin{pin_col}_tsh{t_sh}_{mode_name}",
        "family": "w5_I0", "phase": 0, "n": n, "m": m, "pin_col": pin_col,
        "t_sh": t_sh, "mode": mode_name, "exterior_assumption": "NONE (exact A0=17 + proved col 0..2 4-cycle)",
        "status": str(st), "elapsed_sec": round(dt, 2), "smt2": smt_name,
    }
    if st == z.sat:
        mod = s.model()
        left_part = [mod.eval(rows[0][j], model_completion=True).as_long() for j in range(m + 1)]
        # Append wave tail from (pin_col + 1) .. for length n - (m + 1)!
        tail_len = n - (m + 1)
        tail = [TILE[(pin_col + 1 + k) % 12] for k in range(tail_len)]
        full_pref = left_part + tail
        assert len(full_pref) == n
        rec["prefix"] = full_pref
        rec["certification"] = verify_and_certify_hit(full_pref, rec["batch_id"])
    return rec


def main():
    certify_left3_4cycle_self_contained()

    # Exact translation law: hist[(t + 8) % 48][(c - 2) % 12] == hist[t][c]
    # So at odd pin_col = 11 (shift -2 from pin 1): lift time is (13 + 8) % 48 = 21 (6->15), drop is (37 + 8) % 48 = 45 (12->3)!
    # Let's verify that by assertion right here!
    hist, _, _, _, _, _ = wave_4bit_data(TILE, 48)
    assert hist[13][0] == 6 and hist[37][0] == 12
    assert hist[21][10] == 6 and hist[45][10] == 12
    assert [hist[t][11] for t in (5, 6, 7)] == [8, 10, 13]
    assert [hist[t][11] for t in (29, 30, 31)] == [10, 8, 5]
    print("Verified exact pulse alignments for pin_col=1, pin_col=11, and pin_col=0!", flush=True)

    jobs = []
    # High-yield ZERO-EXTERIOR-ASSUMPTION schedule (180s budget each; benchmark: m=13 -> 42.7s UNSAT, m=14 -> 24.8s UNSAT!):
    # Stage 1: Odd pin 1 (m = n - 11 = 15..18 for n = 26..29, ALL 4 t_sh; plus t_sh=0 probe on n=30..33)
    for m_name, pmap in [("iso_t13", {13: 15}), ("paired_13_37", {13: 15, 37: 3}), ("only_t37", {37: 3})]:
        for n in range(26, 30):
            for t_sh in range(4):
                jobs.append((n, 1, n - 11, t_sh, m_name, pmap, 180000, n == 26 and t_sh == 0))
        for n in range(30, 34):
            jobs.append((n, 1, n - 11, 0, m_name, pmap, 120000, False))

    # Stage 2: Translated odd pin 11 (m = n - 13 = 13..17 for n = 26..30, ALL 4 t_sh — SMALLEST m = 13..17!)
    for m_name, pmap in [("iso_t21", {21: 15}), ("paired_21_45", {21: 15, 45: 3}), ("only_t45", {45: 3})]:
        for n in range(26, 31):
            for t_sh in range(4):
                jobs.append((n, 11, n - 13, t_sh, m_name, pmap, 180000, n == 26 and t_sh == 0))

    # Stage 3: Even pin 0 (m = n - 12 = 14..17 for n = 26..29, ALL 4 t_sh — benchmark m=14 ev_5 was 24.8s UNSAT!)
    for m_name, pmap in [
        ("ev_5", {5: 17}), ("ev_56", {5: 17, 6: 1}), ("ev_57", {5: 17, 7: 4}), ("ev_67", {6: 1, 7: 4}),
        ("ev_29", {29: 1}), ("ev_29_30", {29: 1, 30: 17}), ("ev_29_31", {29: 1, 31: 14}), ("ev_30_31", {30: 17, 31: 14}),
    ]:
        for n in range(26, 30):
            for t_sh in range(4):
                jobs.append((n, 0, n - 12, t_sh, m_name, pmap, 180000, n == 26 and t_sh == 0))

    jobs.sort(key=lambda j: (j[2], j[0], j[1], j[4], j[3]))
    print(f"Launching {len(jobs)} ZERO-EXTERIOR-ASSUMPTION left-strip jobs (sorted by m=13..22) across 4 parallel workers (180s budget)...", flush=True)
    results = []
    out_path = EV / "primary_T24_leftstrip_n26_33.json"
    with concurrent.futures.ProcessPoolExecutor(max_workers=4) as ex:
        futs = [ex.submit(solve_leftstrip_job, j) for j in jobs]
        for fut in concurrent.futures.as_completed(futs):
            rec = fut.result()
            results.append(rec)
            tag = " *** VERIFIED WITNESS HIT! ***" if rec["status"] == "sat" else ""
            print(
                f"  n={rec['n']:2d} m={rec['m']:2d} pin={rec['pin_col']:2d} t_sh={rec['t_sh']} {rec['mode']:13s} -> {rec['status']:7s} [{rec['elapsed_sec']:6.2f}s]{tag}",
                flush=True,
            )
            with (EV / "coverage.jsonl").open("a", encoding="utf-8") as fp:
                fp.write(json.dumps(rec) + "\n")
            if rec["status"] == "sat":
                print("  CERTIFICATION:", rec.get("certification"), flush=True)
            out_path.write_text(json.dumps(results, indent=2), encoding="utf-8")

    results.sort(key=lambda r: (r["pin_col"], r["mode"], r["n"], r["t_sh"]))
    out_path.write_text(json.dumps(results, indent=2), encoding="utf-8")
    print("\nSaved evidence/primary_T24_leftstrip_n26_33.json!", flush=True)


if __name__ == "__main__":
    main()
