"""40% Compute Allocation (§1, §3, §4): Close Remaining Open Zero-Exterior Left-Strip Cases (n = 27..31)
Using Exact 100%-Lossless Theorem A2 (LeftCore[5] on cols 3, 4 across ALL 48 half-steps)!

ZERO attached-exterior assumptions!
Targets:
  1. Final 5 open cases of n=27 (m=16, pin=1): closes n=27 ALL 56/56 zero-exterior UNSAT!
  2. Final 5 open cases of n=29 (m=16, pin=11): closes n=26..29 ALL 48/48 pin=11 zero-exterior UNSAT!
  3. Final 1 open case of n=30 (m=18, pin=0, ev_56, t_sh=3): closes n=26..30 ALL 20/20 ev_56 zero-exterior UNSAT!
  4. Remaining 24 cases of n=29 (m=17, pin=0: ev_57, ev_67, ev_29, ev_29_30, ev_29_31, ev_30_31)!
  5. Open n=28 (m=17, pin=1, iso_t13, 4 shifts) and n=31 (m=19, pin=0, ev_56, 4 shifts)!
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
from research.mixed_seam import C0 as W5_C0, cap, finite_prefix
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


def verify_leftcore5_on_all_48_halfsteps():
    """Verify LeftCore[5] holds on BOTH X_r AND intermediate half-step b_r across all 24 frames of finite_prefix(1)!"""
    from research.mixed_seam import requirement
    cur = list(finite_prefix(1))
    t_sh = L3_TO_IDX[tuple(cur[:3])]
    for r in range(24):
        st_x = (2 * r + t_sh) % 4
        assert tuple(cur[:3]) == tuple(LEFT3_CYCLE[st_x])
        assert (cur[3], cur[4]) in LEFT5_BY_STATE[st_x], f"X_{r}[:5] not in LeftCore[5]: {cur[:5]}"
        # Also compute half-step b_row!
        h, _, _ = requirement(r)
        L = len(cur)
        cf = 0
        d_lo1 = []
        for x in cur:
            sv = x + cf
            cf = 1 if sv >= 10 else 0
            d_lo1.append(sv - 10 if cf else sv)
        cb = 0
        d_hi1 = [0] * L
        for j in range(L - 1, -1, -1):
            sv = cur[j] + cb
            cb = 1 if sv >= 10 else 0
            d_hi1[j] = sv - 10 if cb else sv
        q1 = [8] + [d_lo1[j] + d_hi1[j - 1] for j in range(1, L)] + [(cur[-1] + 10) if h == 0 else (cur[-1] - 10)]
        cf = 0
        g1 = []
        for x in q1:
            sv = x + cf
            cf = 1 if sv >= 10 else 0
            g1.append(sv - 10 if cf else sv)
        cb = h
        h1 = [0] * (L + 1)
        for j in range(L, -1, -1):
            sv = q1[j] + cb
            cb = 1 if sv >= 10 else 0
            h1[j] = sv - 10 if cb else sv
        b_row = [g1[j] + h1[j] for j in range(L + 1)]
        st_b = (2 * r + 1 + t_sh) % 4
        assert tuple(b_row[:3]) == tuple(LEFT3_CYCLE[st_b])
        assert (b_row[3], b_row[4]) in LEFT5_BY_STATE[st_b], f"b_{r}[:5] not in LeftCore[5]: {b_row[:5]}"
        cur = cap(cur, r)
    print("VERIFIED: Theorem A2 (LeftCore[5]) holds on ALL 48 half-steps (X_r AND b_r) of finite_prefix(1)!", flush=True)


def verify_and_certify_hit(pref, tag):
    cand_path = EV / f"WITNESS_LEFTSTRIP_A2_{tag}.json"
    cand_path.write_text(json.dumps({"prefix": pref, "frames": 24, "b": 1}, indent=2), encoding="utf-8")
    cur = list(pref)
    for r in range(24):
        cur = cap(cur, r)
    assert cur == pref + TILE * 2, f"Mismatch in exact T^24 return for {tag}!"
    p = subprocess.run([sys.executable, "-B", "-m", "research.check_seam_witness", str(cand_path)],
                       cwd=str(ROOT), capture_output=True, text=True)
    return {"candidate_file": str(cand_path), "returncode": p.returncode, "stdout": p.stdout.strip(), "stderr": p.stderr.strip()}


def solve_job(job):
    n, pin_col, m, t_sh, mode_name, pulse_map, timeout_ms = job
    P = 48
    L_w = 12
    hist, b_car, H_car, f_car, F_car, _ = wave_4bit_data(TILE, P)

    s = z.SolverFor("QF_BV")
    s.set(timeout=timeout_ms)
    rows = []
    for t in range(P):
        st = (t + t_sh) % 4
        c012 = LEFT3_CYCLE[st]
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
        # Exact 100%-lossless Theorem A2 (LeftCore[5]) on cols 3, 4!
        s.add(z.Or(*[row[3] == z.BitVecVal(v, W) for v in LEFT4_BY_STATE[st]]))
        s.add(z.Or(*[z.And(row[3] == z.BitVecVal(v3, W), row[4] == z.BitVecVal(v4, W))
                     for (v3, v4) in LEFT5_BY_STATE[st]]))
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
        hd, _ = emit_rev_inline(q, z.BoolVal(bool(H_car[t][rn])))
        s.add(F_out[m] == z.BoolVal(bool(F_car[t][pin_col])))
        for j in range(m + 1):
            s.add(g[j] + hd[j] == rnxt[j])

    t0 = time.time()
    st = s.check()
    dt = time.time() - t0
    rec = {
        "batch_id": f"leftstrip_A2_n{n}_pin{pin_col}_m{m}_{mode_name}_tsh{t_sh}",
        "family": "w5_I0", "phase": 0, "n": n, "pin_col": pin_col, "m": m,
        "mode": mode_name, "t_sh": t_sh, "exterior": "ZERO_ASSUMPTION_A2",
        "status": str(st), "elapsed_sec": round(dt, 2),
    }
    if st == z.sat:
        mod = s.model()
        left_part = [mod.eval(rows[0][j], model_completion=True).as_long() for j in range(m + 1)]
        tail_len = n - (m + 1)
        tail = [TILE[(pin_col + 1 + k) % 12] for k in range(tail_len)]
        pref = left_part + tail
        rec["prefix"] = pref
        rec["certification"] = verify_and_certify_hit(pref, f"n{n}_pin{pin_col}_{mode_name}_tsh{t_sh}")
    return rec


def main():
    verify_leftcore5_on_all_48_halfsteps()
    hist, _, _, _, _, _ = wave_4bit_data(TILE, 48)
    assert hist[13][0] == 6 and hist[37][0] == 12
    assert hist[21][10] == 6 and hist[45][10] == 12
    assert [hist[t][11] for t in (5, 6, 7)] == [8, 10, 13]
    assert [hist[t][11] for t in (29, 30, 31)] == [10, 8, 5]
    EVEN_PULSES = {
        "ev_56":    {5: 17, 6: 1},
        "ev_57":    {5: 17, 7: 4},
        "ev_67":    {6: 1,  7: 4},
        "ev_29":    {29: 1},
        "ev_29_30": {29: 1, 30: 17},
        "ev_29_31": {29: 1, 31: 14},
        "ev_30_31": {30: 17, 31: 14},
    }
    jobs = [
        # (n=27 pin=1 m=16 iso_t13 t_sh=2,3 ALREADY CLOSED UNSAT in 159.65s & 123.44s!)
        # 1. Final 3 open cases of n=27 (m=16, pin=1) -> closes ALL 56/56 of n=27!
        (27, 1, 16, 3, "only_t37",     {37: 3},  240000),
        (27, 1, 16, 0, "paired_13_37", {13: 15, 37: 3}, 240000),
        (27, 1, 16, 1, "paired_13_37", {13: 15, 37: 3}, 240000),
        # 2. Final 5 open cases of n=29 (m=16, pin=11) -> closes ALL 48/48 pin=11 for n=26..29!
        (29, 11, 16, 3, "only_t45",     {45: 3},  240000),
        (29, 11, 16, 0, "paired_21_45", {21: 15, 45: 3}, 240000),
        (29, 11, 16, 1, "paired_21_45", {21: 15, 45: 3}, 240000),
        (29, 11, 16, 2, "paired_21_45", {21: 15, 45: 3}, 240000),
        (29, 11, 16, 3, "paired_21_45", {21: 15, 45: 3}, 240000),
        # 3. Final 1 open shift of n=30 ev_56!
        (30, 0, 18, 3, "ev_56", EVEN_PULSES["ev_56"], 240000),
    ]
    # 4. Remaining 24 cases of n=29 (m=17, pin=0: ev_57, ev_67, ev_29..ev_30_31)!
    for name in ("ev_29", "ev_29_30", "ev_57", "ev_67", "ev_29_31", "ev_30_31"):
        for t_sh in range(4):
            jobs.append((29, 0, 17, t_sh, name, EVEN_PULSES[name], 240000))
    # 5. Open n=28 (m=17, pin=1, iso_t13) and n=31 (m=19, pin=0, ev_56)
    for t_sh in range(4):
        jobs.append((28, 1, 17, t_sh, "iso_t13", {13: 15}, 240000))
    for t_sh in range(4):
        jobs.append((31, 0, 19, t_sh, "ev_56", EVEN_PULSES["ev_56"], 240000))

    print(f"Launching {len(jobs)} zero-exterior LeftCore[5] (Theorem A2) jobs across 3 workers (240s cap)...", flush=True)
    out_path = EV / "zero_ext_leftcore5_closures.json"
    results = json.loads(out_path.read_text(encoding="utf-8")) if out_path.exists() else []
    with concurrent.futures.ProcessPoolExecutor(max_workers=3) as ex:
        futs = [ex.submit(solve_job, j) for j in jobs]
        for fut in concurrent.futures.as_completed(futs):
            r = fut.result()
            results.append(r)
            tag = " *** VERIFIED WITNESS! ***" if r["status"] == "sat" else ""
            print(f"  n={r['n']:2d} pin={r['pin_col']:2d} m={r['m']:2d} {r['mode']:13s} t_sh={r['t_sh']} -> {r['status']:7s} [{r['elapsed_sec']:6.2f}s]{tag}", flush=True)
            with (EV / "coverage.jsonl").open("a", encoding="utf-8") as fp:
                fp.write(json.dumps(r) + "\n")
            out_path.write_text(json.dumps(results, indent=2), encoding="utf-8")
    print("\nSaved evidence/zero_ext_leftcore5_closures.json!", flush=True)


if __name__ == "__main__":
    main()
