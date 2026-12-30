"""40% Compute Allocation (§1 & §4): Cache 1,144 Attached Exterior States + Solve M=8..11 Structured & Full Bridges!
Remember exact width mapping for the 1,104-state attached exterior (stem len 11):
  M = 7  -> n = 29 (ALL 8/8 cases ALREADY CLOSED UNSAT!)
  M = 8  -> n = 30
  M = 9  -> n = 31
  M = 10 -> n = 32
  M = 11 -> n = 33
Wait: this runs BOTH:
  1. Caches checkpoints/attached_1144_states.json (0.01s load time forever!).
  2. Structured pulse profiles across M = 8, 9, 10, 11 (covering n = 30..33!) against ALL 1,144 attached states:
     - Odd pin 1 (wo=1): iso_pin1_t13 (13: 6->15), paired_13_37 (13:15 & 37:3), only_t37 (37:3), neither (all wave)!
     - Even pin 0 (wo=0): {5}, {5,6}, {5,7}, {6,7}, translates +24 ({29}, {29,30}, {29,31}, {30,31}), and neither!
     (All 4 exterior phase shifts t_sh in 0..3!)
  3. FULL UNRESTRICTED M = 8 bridges (all 8 (wo, t_sh) cases, ZERO pulse restriction!) against ALL 1,144 states!
Uses ProcessPoolExecutor (4 parallel Z3 workers), logs every job to evidence/coverage.jsonl,
and saves SMT-LIB2 certificates for key solved cases!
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
sys.path.insert(0, str(ROOT / "research/agent_results/mixed-seam-prefix/2026-12-17_0651_agent/experiments"))

import z3 as z
from priority2_1104_intersect import extract_all_1144_attached_states, wave_4bit_data
from resolve_open_bridges_M7_and_L4 import pack_1144_codes
from research.mixed_seam import C0 as W5_C0
from research.self_similar_interior import complement

RUN = Path(__file__).resolve().parent.parent
EV = RUN / "evidence"
CKPT = RUN / "checkpoints"
CACHE_PATH = CKPT / "attached_1144_states.json"


def load_or_build_1144_cache():
    if CACHE_PATH.exists():
        data = json.loads(CACHE_PATH.read_text(encoding="utf-8"))
        return data["codes32"]
    states_list, _ = extract_all_1144_attached_states()
    codes32 = pack_1144_codes(states_list)
    CACHE_PATH.write_text(json.dumps({"n_states": len(codes32), "codes32": codes32}), encoding="utf-8")
    print(f"Cached {len(codes32)} attached exterior cut codes -> {CACHE_PATH.name}", flush=True)
    return codes32


def emit_bv_explicit(s, row, lo_bool, tag, W=5):
    BV0, BV1, BV10 = z.BitVecVal(0, W), z.BitVecVal(1, W), z.BitVecVal(10, W)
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


def emit_rev_explicit(s, row, hi_bool, tag, W=5):
    dr, cr = emit_bv_explicit(s, row[::-1], hi_bool, tag, W=W)
    return dr[::-1], cr[::-1]


def solve_bridge_job(job):
    codes32, M, wo, t_sh, mode_name, pulse_map, timeout_ms, save_smt = job
    tile = [9] + list(W5_C0) + [9] + complement(W5_C0)
    P = 48
    L_w = len(tile)
    hist, b_car, H_car, f_car, F_car, _ = wave_4bit_data(tile, P)
    W = 5
    BV18 = z.BitVecVal(18, W)

    s = z.SolverFor("QF_BV")
    s.set(timeout=timeout_ms)
    ext_f = [z.Bool(f"ef_{k}") for k in range(4)]
    ext_b = [z.Bool(f"eb_{k}") for k in range(4)]
    ext_F = [z.Bool(f"eF_{k}") for k in range(4)]
    ext_H = [z.Bool(f"eH_{k}") for k in range(4)]
    ext_dhi = [z.BitVec(f"edhi_{k}", W) for k in range(4)]

    car16_bv = z.Concat(*[
        z.Concat(
            z.If(ext_H[k], z.BitVecVal(1, 1), z.BitVecVal(0, 1)),
            z.If(ext_F[k], z.BitVecVal(1, 1), z.BitVecVal(0, 1)),
            z.If(ext_b[k], z.BitVecVal(1, 1), z.BitVecVal(0, 1)),
            z.If(ext_f[k], z.BitVecVal(1, 1), z.BitVecVal(0, 1)),
        )
        for k in range(3, -1, -1)
    ])
    dhi16_bv = z.Concat(*[z.Extract(3, 0, ext_dhi[k]) for k in range(3, -1, -1)])
    for k in range(4):
        s.add(z.Extract(4, 4, ext_dhi[k]) == z.BitVecVal(0, 1))
    full32 = z.Concat(dhi16_bv, car16_bv)
    s.add(z.Or(*[full32 == z.BitVecVal(c32, 32) for c32 in codes32]))

    rows = [[z.BitVec(f"p_{t}_{j}", W) for j in range(M)] for t in range(P)]
    for t in range(P):
        for j in range(M):
            s.add(z.ULE(rows[t][j], BV18))

    # Optional structured pulse lock on col M-1 (adjacent to pin_col = wo)
    if pulse_map is not None:
        jm = (wo - 1) % L_w
        for t in range(P):
            val = pulse_map.get(t, hist[t][jm])
            s.add(rows[t][M - 1] == z.BitVecVal(val, W))

    pin_col = [z.BitVecVal(hist[t][wo], W) for t in range(P)]
    rn = (wo + 1) % L_w
    for t in range(P):
        k = (t + t_sh) % 4
        row_full = rows[t] + [pin_col[t]]
        row_nxt = rows[(t + 1) % P] + [pin_col[(t + 1) % P]]
        d_lo, f_out = emit_bv_explicit(s, row_full, ext_f[k], f"g{t}l")
        d_hi, b_out = emit_rev_explicit(s, row_full, z.BoolVal(bool(b_car[t][rn])), f"g{t}r")
        s.add(b_out[0] == ext_b[k])
        s.add(f_out[M] == z.BoolVal(bool(f_car[t][wo])))
        q = [z.BitVec(f"q_{t}_{j}", W) for j in range(M + 1)]
        s.add(q[0] == d_lo[0] + ext_dhi[k])
        for j in range(1, M + 1):
            s.add(q[j] == d_lo[j] + d_hi[j - 1])
        g, F_out = emit_bv_explicit(s, q, ext_F[k], f"s{t}l")
        h_d, H_out = emit_rev_explicit(s, q, z.BoolVal(bool(H_car[t][rn])), f"s{t}r")
        s.add(H_out[0] == ext_H[k])
        s.add(F_out[M] == z.BoolVal(bool(F_car[t][wo])))
        for j in range(M + 1):
            s.add(g[j] + h_d[j] == row_nxt[j])

    smt_name = None
    if save_smt:
        smt_name = f"bridge1144_M{M}_wo{wo}_tsh{t_sh}_{mode_name}.smt2"
        (CKPT / smt_name).write_text(s.to_smt2(), encoding="utf-8")

    t0 = time.time()
    st = s.check()
    dt = time.time() - t0
    rec = {
        "batch_id": f"bridge1144_w5_M{M}_wo{wo}_tsh{t_sh}_{mode_name}",
        "family": "w5_I0", "M": M, "wo": wo, "t_sh": t_sh,
        "mode": mode_name, "n_exterior_states": len(codes32),
        "status": str(st), "elapsed_sec": round(dt, 2),
        "smt2": smt_name,
    }
    if st == z.sat:
        m = s.model()
        rec["code32"] = m.eval(full32, model_completion=True).as_long()
        rec["p0"] = [m.eval(rows[0][j], model_completion=True).as_long() for j in range(M)]
        (EV / f"SAT_BRIDGE_{rec['batch_id']}.json").write_text(json.dumps(rec, indent=2), encoding="utf-8")
    return rec


def main():
    codes32 = load_or_build_1144_cache()

    # Exact pulse value maps on col M-1:
    # Odd pin 1 (jm=0): hist[13][0]=6 -> 15; hist[37][0]=12 -> 3
    odd_modes = [
        ("iso_t13", {13: 15}),
        ("paired_13_37", {13: 15, 37: 3}),
        ("only_t37", {37: 3}),
        ("neither", {}),
    ]
    # Even pin 0 (jm=11): hist[5..7][11]=[8,10,13] -> [17,1,4]; hist[29..31][11]=[10,8,5] -> [1,17,14]
    even_modes = [
        ("ev_5", {5: 17}),
        ("ev_56", {5: 17, 6: 1}),
        ("ev_57", {5: 17, 7: 4}),
        ("ev_67", {6: 1, 7: 4}),
        ("ev_29", {29: 1}),
        ("ev_29_30", {29: 1, 30: 17}),
        ("ev_29_31", {29: 1, 31: 14}),
        ("ev_30_31", {30: 17, 31: 14}),
        ("ev_neither", {}),
    ]

    jobs = []
    # Phase A: Structured M = 8, 9, 10, 11 odd pin 1 (iso_t13 FIRST across all M, then paired/only_t37/neither!)
    for m_name, pmap in odd_modes:
        for M in (8, 9, 10, 11):
            for t_sh in range(4):
                jobs.append((codes32, M, 1, t_sh, m_name, pmap, 60000, M == 8 and t_sh == 0))

    # Phase B: Structured M = 8, 9 even pin 0 subsets ({5}, {5,6}, {5,7}, {6,7} + +24 translates!)
    for m_name, pmap in even_modes:
        for M in (8, 9):
            for t_sh in range(4):
                jobs.append((codes32, M, 0, t_sh, m_name, pmap, 60000, M == 8 and t_sh == 0))

    # Phase C: FULL UNRESTRICTED M = 8 bridges (all 8 (wo, t_sh), 180s budget each!)
    for wo in (1, 0):
        for t_sh in range(4):
            jobs.append((codes32, 8, wo, t_sh, "unrestricted", None, 180000, True))

    print(f"Launching {len(jobs)} 1,144-state bridge jobs across 4 parallel workers...", flush=True)
    results = []
    with concurrent.futures.ProcessPoolExecutor(max_workers=4) as ex:
        futs = [ex.submit(solve_bridge_job, j) for j in jobs]
        for fut in concurrent.futures.as_completed(futs):
            rec = fut.result()
            results.append(rec)
            tag = "*** SAT HIT! ***" if rec["status"] == "sat" else ""
            print(
                f"  M={rec['M']:2d} wo={rec['wo']} t_sh={rec['t_sh']} {rec['mode']:13s} -> {rec['status']:7s} [{rec['elapsed_sec']:6.2f}s] {tag}",
                flush=True,
            )
            with (EV / "coverage.jsonl").open("a", encoding="utf-8") as fp:
                fp.write(json.dumps(rec) + "\n")

    results.sort(key=lambda r: (r["M"], r["wo"], r["mode"], r["t_sh"]))
    (EV / "bridges_1144_M8_11_structured_and_M8_full.json").write_text(json.dumps(results, indent=2), encoding="utf-8")
    n_sat = sum(1 for r in results if r["status"] == "sat")
    n_unsat = sum(1 for r in results if r["status"] == "unsat")
    n_unk = sum(1 for r in results if r["status"] == "unknown")
    print(f"\nCOMPLETE! SAT={n_sat}, UNSAT={n_unsat}, UNKNOWN={n_unk}. Saved evidence/bridges_1144_M8_11_structured_and_M8_full.json", flush=True)


if __name__ == "__main__":
    main()
