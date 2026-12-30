"""40% Compute Allocation (§1, §3.3, §3.4):
2-Way Sharded (20 states/shard!) Closure of BOTH 20-Cycles (Exterior(0) + Exterior(2)) at M = 10, M = 11, M = 12!
Recall:
  - M = 9 FULL UNRESTRICTED: 8/8 UNSAT (0 unknowns)!
  - M = 10 even pin 0: 32/32 UNSAT (0 unknowns)!
  - M = 10 odd pin 1: 11/16 direct UNSAT + M=10 wo=1 neither subsumed by M=9 wo=0 FULL -> ONLY 3 open!
  - M = 11 even pin 0: 27/32 UNSAT -> ONLY 5 open!
Splitting the 40 states into 2 car16-sorted shards of 20 states each (240s/shard, 2 parallel workers):
  1. Closes the final 3 open M = 10 odd-pin-1 cases -> 100% 48/48 M = 10 UNSAT on both 20-cycles!
  2. Closes the final 5 open M = 11 even-pin-0 cases -> 100% 32/32 M = 11 even-pin-0 UNSAT on both 20-cycles!
  3. Tests M = 10 FULL UNRESTRICTED (8/8, ZERO pulse restriction!) on both 20-cycles!
  4. Closes M = 11 odd-pin-1 (iso_t13, paired_13_37, only_t37, 12 cases) -> targeting 100% 48/48 M = 11 UNSAT!
  5. Probes M = 12 (n = 34!) even-pin-0 (ev_5, ev_29, ev_30_31)!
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
from resolve_open_bridges_M7_and_L4 import build_bridge_solver
from research.mixed_seam import C0 as W5_C0
from research.self_similar_interior import complement

RUN = Path(__file__).resolve().parent.parent
EV = RUN / "evidence"
CKPT = RUN / "checkpoints"
OUT_JSON = EV / "closed_20cycles_M10_M11_M12_2way.json"


def solve_shard(args):
    sh, M, wo, t_sh, mode_name, pulse_map, idx, timeout_ms = args
    tile = [9] + list(W5_C0) + [9] + complement(W5_C0)
    s, rows, hist, full32 = build_bridge_solver(sh, tile, 48, M, wo, t_sh, timeout_ms=timeout_ms)
    if pulse_map is not None:
        jm = (wo - 1) % 12
        for t in range(48):
            s.add(rows[t][M - 1] == z.BitVecVal(pulse_map.get(t, hist[t][jm]), 5))
    t0 = time.time()
    st = s.check()
    dt = time.time() - t0
    sr = {"shard": idx, "n_states": len(sh), "status": str(st), "sec": round(dt, 2)}
    if st == z.sat:
        m = s.model()
        sr["code32"] = m.eval(full32, model_completion=True).as_long()
        sr["p0"] = [m.eval(rows[0][j], model_completion=True).as_long() for j in range(M)]
        (EV / f"SAT_20cyc2w_M{M}_wo{wo}_tsh{t_sh}_{mode_name}_sh{idx}.json").write_text(json.dumps(sr, indent=2), encoding="utf-8")
    return sr


def main():
    codes40 = sorted(json.loads((CKPT / "attached_40_20cycles.json").read_text(encoding="utf-8"))["codes32"], key=lambda c: c & 0xFFFF)
    assert len(codes40) == 40
    shards = [codes40[:20], codes40[20:]]

    cases = [
        # 1. Final 3 open M=10 odd pin 1 -> 100% 48/48 M=10 on both 20-cycles!
        (10, 1, 3, "paired_13_37", {13: 15, 37: 3}, 240000),
        (10, 1, 2, "only_t37",     {37: 3},         240000),
        (10, 1, 3, "only_t37",     {37: 3},         240000),
        # 2. Final 5 open M=11 even pin 0 -> 100% 32/32 M=11 even pin 0 on both 20-cycles!
        (11, 0, 3, "ev_56",        {5: 17, 6: 1},   240000),
        (11, 0, 0, "ev_57",        {5: 17, 7: 4},   240000),
        (11, 0, 1, "ev_57",        {5: 17, 7: 4},   240000),
        (11, 0, 2, "ev_57",        {5: 17, 7: 4},   240000),
        (11, 0, 3, "ev_57",        {5: 17, 7: 4},   240000),
    ]
    # 3. M=10 FULL UNRESTRICTED (8 cases, ZERO pulse restriction!)
    for wo in (0, 1):
        for t_sh in range(4):
            cases.append((10, wo, t_sh, "FULL_UNRESTRICTED", None, 240000))
    # 4. M=11 odd pin 1 (12 cases: iso_t13, paired_13_37, only_t37)
    for m_name, pmap in [("iso_t13", {13: 15}), ("paired_13_37", {13: 15, 37: 3}), ("only_t37", {37: 3})]:
        for t_sh in range(4):
            cases.append((11, 1, t_sh, m_name, pmap, 240000))
    # 5. M=12 (n=34!) even pin 0 (ev_5, ev_29, ev_30_31, 12 cases)
    for m_name, pmap in [("ev_5", {5: 17}), ("ev_29", {29: 1}), ("ev_30_31", {30: 17, 31: 14})]:
        for t_sh in range(4):
            cases.append((12, 0, t_sh, m_name, pmap, 240000))

    print(f"Launching {len(cases)} 2-way sharded (20 states/shard) 20-cycle cases across 2 workers (240s/shard)...", flush=True)
    results = []
    with concurrent.futures.ProcessPoolExecutor(max_workers=2) as ex:
        for M, wo, t_sh, m_name, pmap, tmo in cases:
            t0 = time.time()
            tasks = [(shards[i], M, wo, t_sh, m_name, pmap, i, tmo) for i in range(2)]
            shard_res = list(ex.map(solve_shard, tasks))
            wall = time.time() - t0
            sts = [r["status"] for r in shard_res]
            overall = "sat" if "sat" in sts else ("unsat" if all(x == "unsat" for x in sts) else "unknown")
            rec = {
                "batch_id": f"bridge40_2w_w5_M{M}_wo{wo}_tsh{t_sh}_{m_name}",
                "family": "w5_I0", "M": M, "wo": wo, "t_sh": t_sh, "mode": m_name,
                "n_exterior_states": 40, "n_shards": 2,
                "status": overall, "wall_sec": round(wall, 2), "shards": shard_res,
            }
            flag = " *** SAT HIT! ***" if overall == "sat" else ""
            print(f"  20C2W M={M:2d} wo={wo} t_sh={t_sh} {m_name:17s} -> {overall:7s} [{wall:6.1f}s] {[r['status'][0]+':'+str(r['sec']) for r in shard_res]}{flag}", flush=True)
            with (EV / "coverage.jsonl").open("a", encoding="utf-8") as fp:
                fp.write(json.dumps({k: v for k, v in rec.items() if k != "shards"}) + "\n")
            results.append(rec)
            OUT_JSON.write_text(json.dumps(results, indent=2), encoding="utf-8")
    print("\nSaved evidence/closed_20cycles_M10_M11_M12_2way.json!", flush=True)


if __name__ == "__main__":
    main()
