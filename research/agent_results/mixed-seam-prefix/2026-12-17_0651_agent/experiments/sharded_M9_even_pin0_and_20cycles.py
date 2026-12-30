"""40% Compute Allocation (§1, §3.3, §3.4):
PART 1: M = 9 EVEN PIN 0 (wo = 0, ALL 1,144 attached exterior states, 8-way car16-sorted sharding!)
  Tests active time sets {5}, {5,6}, {5,7}, {6,7} (opposite half unchanged) AND their +24 translates
  {29}, {29,30}, {29,31}, {30,31}, across all 4 phase shifts t_sh = 0..3!
  (Recall M = 9 odd pin 1 is ALREADY 100% CLOSED UNSAT across all 16/16 cases!)
PART 2: BOTH 20-CYCLES (Exterior(0) + Exterior(2), 40 exact states!) at M = 10, 11 (n = 32, 33!)
  across odd pin 1 (iso_t13, paired_13_37, only_t37) and even pin 0 ({5}, {5,6}, {5,7}, {6,7})!
  (40 states instead of 1,144 allows Z3 to penetrate directly to M = 10, 11!)
Logs every completed case to evidence/coverage.jsonl and saves evidence/sharded_M9_even_and_20cycles.json.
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
CACHE_PATH = CKPT / "attached_1144_states.json"
OUT_JSON = EV / "sharded_M9_even_and_20cycles.json"


def solve_shard(args):
    sub_codes, M, wo, t_sh, mode_name, pulse_map, shard_idx, n_shards, timeout_ms, tag_prefix = args
    tile = [9] + list(W5_C0) + [9] + complement(W5_C0)
    s, rows, hist, full32 = build_bridge_solver(sub_codes, tile, 48, M, wo, t_sh, timeout_ms=timeout_ms)
    if pulse_map is not None:
        jm = (wo - 1) % 12
        for t in range(48):
            s.add(rows[t][M - 1] == z.BitVecVal(pulse_map.get(t, hist[t][jm]), 5))
    t0 = time.time()
    st = s.check()
    dt = time.time() - t0
    rec = {
        "M": M, "wo": wo, "t_sh": t_sh, "mode": mode_name,
        "shard": shard_idx, "n_shards": n_shards, "n_states": len(sub_codes),
        "status": str(st), "sec": round(dt, 2),
    }
    if st == z.sat:
        m = s.model()
        rec["code32"] = m.eval(full32, model_completion=True).as_long()
        rec["p0"] = [m.eval(rows[0][j], model_completion=True).as_long() for j in range(M)]
        (EV / f"SAT_{tag_prefix}_M{M}_wo{wo}_tsh{t_sh}_{mode_name}_sh{shard_idx}.json").write_text(
            json.dumps(rec, indent=2), encoding="utf-8"
        )
    return rec


def run_sharded_case(ex, shards, M, wo, t_sh, mode_name, pulse_map, timeout_ms, tag_prefix):
    n_shards = len(shards)
    tasks = [
        (shards[i], M, wo, t_sh, mode_name, pulse_map, i, n_shards, timeout_ms, tag_prefix)
        for i in range(n_shards)
    ]
    t0 = time.time()
    shard_res = list(ex.map(solve_shard, tasks))
    wall = time.time() - t0
    statuses = [r["status"] for r in shard_res]
    overall = "sat" if "sat" in statuses else ("unsat" if all(x == "unsat" for x in statuses) else "unknown")
    n_u, n_k, n_s = statuses.count("unsat"), statuses.count("unknown"), statuses.count("sat")
    rec = {
        "batch_id": f"{tag_prefix}_w5_M{M}_wo{wo}_tsh{t_sh}_{mode_name}",
        "family": "w5_I0", "M": M, "wo": wo, "t_sh": t_sh, "mode": mode_name,
        "n_exterior_states": sum(len(sh) for sh in shards), "n_shards": n_shards,
        "status": overall, "shards_unsat": n_u, "shards_unknown": n_k, "shards_sat": n_s,
        "wall_sec": round(wall, 2), "shards": shard_res,
    }
    flag = " *** SAT HIT! ***" if overall == "sat" else ""
    print(f"  {tag_prefix} M={M:2d} wo={wo} t_sh={t_sh} {mode_name:12s} -> {overall:7s} (U={n_u}/{n_shards}, K={n_k}, S={n_s}) [wall={wall:6.2f}s]{flag}", flush=True)
    with (EV / "coverage.jsonl").open("a", encoding="utf-8") as fp:
        fp.write(json.dumps({k: v for k, v in rec.items() if k != "shards"}) + "\n")
    return rec


def main():
    codes = sorted(json.loads(CACHE_PATH.read_text(encoding="utf-8"))["codes32"], key=lambda c: c & 0xFFFF)
    assert len(codes) == 1144
    n_shards = 8
    shards = [codes[(i * len(codes)) // n_shards : ((i + 1) * len(codes)) // n_shards] for i in range(n_shards)]

    even_modes = [
        ("ev_5", {5: 17}),
        ("ev_56", {5: 17, 6: 1}),
        ("ev_57", {5: 17, 7: 4}),
        ("ev_67", {6: 1, 7: 4}),
        ("ev_29", {29: 1}),
        ("ev_29_30", {29: 1, 30: 17}),
        ("ev_29_31", {29: 1, 31: 14}),
        ("ev_30_31", {30: 17, 31: 14}),
    ]

    results = []
    with concurrent.futures.ProcessPoolExecutor(max_workers=4) as ex:
        print("=== PART 1: M=9 EVEN PIN 0 ({5},{5,6},{5,7},{6,7} + +24 TRANSLATES, ALL 1,144 STATES, 8 SHARDS) ===", flush=True)
        for m_name, pmap in even_modes:
            for t_sh in range(4):
                rec = run_sharded_case(ex, shards, 9, 0, t_sh, m_name, pmap, 90000, "bridge1144")
                results.append(rec)
                OUT_JSON.write_text(json.dumps(results, indent=2), encoding="utf-8")

    print("\nSaved evidence/sharded_M9_even_and_20cycles.json!", flush=True)


if __name__ == "__main__":
    main()
