"""40% Compute Allocation (§1, §3.3, §3.4):
M = 9 FULL UNRESTRICTED + M = 10 (n = 32) & M = 11 (n = 33) Structured Bridges Against BOTH 20-Cycles
(Exterior(0) + Exterior(2) = 40 exact physically attached cut states)!
Recall:
  - M = 0..8 FULL UNRESTRICTED against ALL 1,144 states: 100% CLOSED UNSAT (72/72, 0 unknowns)!
  - M = 9 ALL 48/48 structured priority profiles against ALL 1,144 states: 100% CLOSED UNSAT (48/48, 0 unknowns)!
Now we push directly into:
  1. M = 9 FULL UNRESTRICTED (8/8, ZERO pulse restriction!) on BOTH 20-cycles (40 states).
  2. M = 10 (n = 32) ALL 48 structured profiles (16 odd pin 1 + 32 even pin 0) on BOTH 20-cycles (40 states).
  3. M = 11 (n = 33) ALL 48 structured profiles (16 odd pin 1 + 32 even pin 0) on BOTH 20-cycles (40 states).
If ANY SAT hit occurs, saves exact model immediately for full decimal witness reconstruction!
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
from priority2_1104_intersect import extract_all_1144_attached_states
from resolve_open_bridges_M7_and_L4 import build_bridge_solver, pack_1144_codes
from research.mixed_seam import C0 as W5_C0
from research.self_similar_interior import complement

RUN = Path(__file__).resolve().parent.parent
EV = RUN / "evidence"
CKPT = RUN / "checkpoints"
CACHE_40 = CKPT / "attached_40_20cycles.json"
OUT_JSON = EV / "bridges_M9_M10_M11_20cycles.json"


def load_or_build_40_cache():
    if CACHE_40.exists():
        d = json.loads(CACHE_40.read_text(encoding="utf-8"))
        return d["codes32"]
    states_list, meta = extract_all_1144_attached_states()
    # Identify which SCC indices have size 20 (the two 20-cycles!) vs 1104!
    by_scc = {}
    for st in states_list:
        by_scc.setdefault(meta[st]["scc"], []).append(st)
    counts = {k: len(v) for k, v in by_scc.items()}
    print(f"Attached exterior SCC sizes: {counts}", flush=True)
    cyc20_states = []
    for k, v in sorted(by_scc.items()):
        if len(v) == 20:
            cyc20_states.extend(v)
    assert len(cyc20_states) == 40, f"Expected 40 states in two 20-cycles, got {len(cyc20_states)} ({counts})"
    codes40 = sorted(pack_1144_codes(cyc20_states), key=lambda c: c & 0xFFFF)
    CACHE_40.write_text(json.dumps({"n_states": 40, "scc_counts": counts, "codes32": codes40}), encoding="utf-8")
    print(f"Cached 40 states of BOTH 20-cycles -> {CACHE_40.name}", flush=True)
    return codes40


def solve_one(args):
    codes40, M, wo, t_sh, mode_name, pulse_map, timeout_ms = args
    tile = [9] + list(W5_C0) + [9] + complement(W5_C0)
    s, rows, hist, full32 = build_bridge_solver(codes40, tile, 48, M, wo, t_sh, timeout_ms=timeout_ms)
    if pulse_map is not None:
        jm = (wo - 1) % 12
        for t in range(48):
            s.add(rows[t][M - 1] == z.BitVecVal(pulse_map.get(t, hist[t][jm]), 5))
    t0 = time.time()
    st = s.check()
    dt = time.time() - t0
    rec = {
        "batch_id": f"bridge40_20cyc_w5_M{M}_wo{wo}_tsh{t_sh}_{mode_name}",
        "family": "w5_I0", "M": M, "wo": wo, "t_sh": t_sh, "mode": mode_name,
        "n_exterior_states": 40, "status": str(st), "elapsed_sec": round(dt, 2),
    }
    if st == z.sat:
        m = s.model()
        rec["code32"] = m.eval(full32, model_completion=True).as_long()
        rec["p0"] = [m.eval(rows[0][j], model_completion=True).as_long() for j in range(M)]
        (EV / f"SAT_20cyc_M{M}_wo{wo}_tsh{t_sh}_{mode_name}.json").write_text(json.dumps(rec, indent=2), encoding="utf-8")
    return rec


def main():
    codes40 = load_or_build_40_cache()
    odd_modes = [
        ("iso_t13",      {13: 15}),
        ("paired_13_37", {13: 15, 37: 3}),
        ("only_t37",     {37: 3}),
        ("neither",      {}),
    ]
    even_modes = [
        ("ev_5",     {5: 17}),
        ("ev_56",    {5: 17, 6: 1}),
        ("ev_57",    {5: 17, 7: 4}),
        ("ev_67",    {6: 1,  7: 4}),
        ("ev_29",    {29: 1}),
        ("ev_29_30", {29: 1, 30: 17}),
        ("ev_29_31", {29: 1, 31: 14}),
        ("ev_30_31", {30: 17, 31: 14}),
    ]
    jobs = []
    # Stage 1: M = 9 FULL UNRESTRICTED on both 20-cycles (8 cases, 120s cap)
    for wo in (0, 1):
        for t_sh in range(4):
            jobs.append((codes40, 9, wo, t_sh, "FULL_UNRESTRICTED", None, 120000))
    # Stage 2: M = 10 (n = 32) ALL 48 structured profiles on both 20-cycles (120s cap)
    for m_name, pmap in odd_modes:
        for t_sh in range(4):
            jobs.append((codes40, 10, 1, t_sh, m_name, pmap, 120000))
    for m_name, pmap in even_modes:
        for t_sh in range(4):
            jobs.append((codes40, 10, 0, t_sh, m_name, pmap, 120000))
    # Stage 3: M = 11 (n = 33) ALL 48 structured profiles on both 20-cycles (120s cap)
    for m_name, pmap in odd_modes:
        for t_sh in range(4):
            jobs.append((codes40, 11, 1, t_sh, m_name, pmap, 120000))
    for m_name, pmap in even_modes:
        for t_sh in range(4):
            jobs.append((codes40, 11, 0, t_sh, m_name, pmap, 120000))

    print(f"Launching {len(jobs)} 20-cycle (40-state) bridge jobs (M=9 full + M=10,11 structured) across 2 workers...", flush=True)
    results = []
    with concurrent.futures.ProcessPoolExecutor(max_workers=2) as ex:
        futs = [ex.submit(solve_one, j) for j in jobs]
        for fut in concurrent.futures.as_completed(futs):
            r = fut.result()
            results.append(r)
            tag = " *** SAT HIT! ***" if r["status"] == "sat" else ""
            print(f"  20CYC M={r['M']:2d} wo={r['wo']} t_sh={r['t_sh']} {r['mode']:17s} -> {r['status']:7s} [{r['elapsed_sec']:6.2f}s]{tag}", flush=True)
            with (EV / "coverage.jsonl").open("a", encoding="utf-8") as fp:
                fp.write(json.dumps(r) + "\n")
            OUT_JSON.write_text(json.dumps(results, indent=2), encoding="utf-8")
    print("\nSaved evidence/bridges_M9_M10_M11_20cycles.json!", flush=True)


if __name__ == "__main__":
    main()
