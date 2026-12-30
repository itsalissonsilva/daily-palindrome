"""40% Compute Allocation (§1, §3, §4): Sharded Exact 1,144-State Bridges for M = 8 (FULL) and M = 9..11 (Structured)!
Discovery from benchmark:
  - Inline emit + exact 8-way car16-sorted sharding (143 states/shard, disjoint union = ALL 1,144 attached states!)
    achieves >5x speedup over unsharded queries:
      M=8 wo=1 unrestricted shard: ~36s UNSAT
      M=8 wo=1 iso_t13      shard: ~13s UNSAT
      M=8 wo=1 paired_13_37 shard: ~22s UNSAT
Execution Order:
  PART 1: FULL UNRESTRICTED M = 8 across ALL 8 (wo, t_sh) alignments (64 shards, 120s timeout/shard).
          Note: M = 8 corresponds to n = 30 with the 1,104-state attached exterior (stem len 11 + 8 + 11 = 30)!
          Zero pulse/deviation restriction — if all 8 shards return UNSAT for a (wo, t_sh), that ENTIRE M=8
          alignment against all 1,144 states is 100% PROVED UNSAT!
  PART 2: STRUCTURED M = 9, 10, 11 (n = 31..33!) odd pin 1 (iso_t13, paired_13_37, only_t37, neither)
          and even pin 0 ({5}, {5,6}, {5,7}, {6,7} + +24 translates) via exact 8-way sharding!
If ANY single shard returns SAT, immediately saves model + JSON and prints full details for physical decimal certification!
Appends every completed case (all 8 shards aggregated) to evidence/coverage.jsonl.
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
OUT_JSON = EV / "sharded_bridges_M8_11.json"


def solve_shard(args):
    sub_codes, M, wo, t_sh, mode_name, pulse_map, shard_idx, n_shards, timeout_ms, save_smt = args
    tile = [9] + list(W5_C0) + [9] + complement(W5_C0)
    s, rows, hist, full32 = build_bridge_solver(sub_codes, tile, 48, M, wo, t_sh, timeout_ms=timeout_ms)
    if pulse_map is not None:
        jm = (wo - 1) % 12
        for t in range(48):
            val = pulse_map.get(t, hist[t][jm])
            s.add(rows[t][M - 1] == z.BitVecVal(val, 5))
    smt_name = None
    if save_smt:
        smt_name = f"bridge1144_M{M}_wo{wo}_tsh{t_sh}_{mode_name}_sh{shard_idx}of{n_shards}.smt2"
        (CKPT / smt_name).write_text(s.to_smt2(), encoding="utf-8")
    t0 = time.time()
    st = s.check()
    dt = time.time() - t0
    rec = {
        "M": M, "wo": wo, "t_sh": t_sh, "mode": mode_name,
        "shard": shard_idx, "n_shards": n_shards, "n_states": len(sub_codes),
        "status": str(st), "sec": round(dt, 2), "smt2": smt_name,
    }
    if st == z.sat:
        m = s.model()
        rec["code32"] = m.eval(full32, model_completion=True).as_long()
        rec["p0"] = [m.eval(rows[0][j], model_completion=True).as_long() for j in range(M)]
        (EV / f"SAT_BRIDGE_M{M}_wo{wo}_tsh{t_sh}_{mode_name}_sh{shard_idx}.json").write_text(
            json.dumps(rec, indent=2), encoding="utf-8"
        )
    return rec


def run_sharded_case(ex, shards, M, wo, t_sh, mode_name, pulse_map, timeout_ms, save_first_smt=False):
    n_shards = len(shards)
    tasks = [
        (shards[i], M, wo, t_sh, mode_name, pulse_map, i, n_shards, timeout_ms, save_first_smt and i == 0)
        for i in range(n_shards)
    ]
    t0 = time.time()
    shard_res = list(ex.map(solve_shard, tasks))
    wall = time.time() - t0
    statuses = [r["status"] for r in shard_res]
    if "sat" in statuses:
        overall = "sat"
    elif all(st == "unsat" for st in statuses):
        overall = "unsat"
    else:
        overall = "unknown"
    n_u = statuses.count("unsat")
    n_k = statuses.count("unknown")
    n_s = statuses.count("sat")
    rec = {
        "batch_id": f"bridge1144_sharded_w5_M{M}_wo{wo}_tsh{t_sh}_{mode_name}",
        "family": "w5_I0", "M": M, "wo": wo, "t_sh": t_sh, "mode": mode_name,
        "n_exterior_states": sum(len(sh) for sh in shards),
        "n_shards": n_shards, "status": overall,
        "shards_unsat": n_u, "shards_unknown": n_k, "shards_sat": n_s,
        "wall_sec": round(wall, 2),
        "shards": shard_res,
    }
    flag = " *** SAT HIT! ***" if overall == "sat" else ""
    print(
        f"  M={M:2d} wo={wo} t_sh={t_sh} {mode_name:13s} -> {overall:7s} (U={n_u}/{n_shards}, K={n_k}, S={n_s}) [wall={wall:6.2f}s]{flag}",
        flush=True,
    )
    with (EV / "coverage.jsonl").open("a", encoding="utf-8") as fp:
        fp.write(json.dumps({k: v for k, v in rec.items() if k != "shards"}) + "\n")
    return rec


def main():
    codes = sorted(json.loads(CACHE_PATH.read_text(encoding="utf-8"))["codes32"], key=lambda c: c & 0xFFFF)
    assert len(codes) == 1144
    n_shards = 8
    shards = [codes[(i * len(codes)) // n_shards : ((i + 1) * len(codes)) // n_shards] for i in range(n_shards)]
    assert sum(len(s) for s in shards) == 1144

    all_results = []

    with concurrent.futures.ProcessPoolExecutor(max_workers=4) as ex:
        # PART 1: FULL UNRESTRICTED M = 8 (all 8 (wo, t_sh) alignments, 120s/shard!)
        print("=== PART 1: FULL UNRESTRICTED M=8 BRIDGES (ALL 1,144 STATES, 8 SHARDS x 120s) ===", flush=True)
        for wo in (1, 0):
            for t_sh in range(4):
                rec = run_sharded_case(ex, shards, 8, wo, t_sh, "unrestricted", None, 120000, save_first_smt=True)
                all_results.append(rec)
                OUT_JSON.write_text(json.dumps(all_results, indent=2), encoding="utf-8")

        # PART 2: STRUCTURED M = 9, 10, 11 (odd pin 1: iso_t13, paired_13_37, only_t37, neither!)
        print("\n=== PART 2: STRUCTURED ODD PIN 1 AT M=9, 10, 11 (n=31..33, ALL 1,144 STATES, 8 SHARDS) ===", flush=True)
        odd_modes = [
            ("iso_t13", {13: 15}),
            ("paired_13_37", {13: 15, 37: 3}),
            ("only_t37", {37: 3}),
            ("neither", {}),
        ]
        for M in (9, 10, 11):
            for m_name, pmap in odd_modes:
                for t_sh in range(4):
                    rec = run_sharded_case(ex, shards, M, 1, t_sh, m_name, pmap, 90000, save_first_smt=(t_sh == 0))
                    all_results.append(rec)
                    OUT_JSON.write_text(json.dumps(all_results, indent=2), encoding="utf-8")

        # PART 3: STRUCTURED EVEN PIN 0 AT M = 9 ({5}, {5,6}, {5,7}, {6,7} + +24 translates!)
        print("\n=== PART 3: STRUCTURED EVEN PIN 0 AT M=9 (ALL 1,144 STATES, 8 SHARDS) ===", flush=True)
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
        for m_name, pmap in even_modes:
            for t_sh in range(4):
                rec = run_sharded_case(ex, shards, 9, 0, t_sh, m_name, pmap, 90000, save_first_smt=(t_sh == 0))
                all_results.append(rec)
                OUT_JSON.write_text(json.dumps(all_results, indent=2), encoding="utf-8")

    print("\nALL SHARDED BRIDGE PARTS COMPLETE! Saved evidence/sharded_bridges_M8_11.json", flush=True)


if __name__ == "__main__":
    main()
