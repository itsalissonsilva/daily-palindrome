"""40%/25% Compute Allocation:
Stage 1: 16-Way car16-Sorted Sharded M = 9 (n = 31 + L_loop) FULL UNRESTRICTED (ZERO pulse restrictions!)
  Against ALL 1,144 Attached Exterior States (71-72 states/shard, 180s/shard, 2 workers)!
  (Extends full unrestricted 1,144-state exclusion from M = 0..8 [72/72] to M = 0..9 [80/80]!)
Stage 2: 2-Way Sharded (20 states/shard) BOTH 20-Cycles at M = 11 FULL UNRESTRICTED (8/8, ZERO pulse restrictions!)
  + M = 12 (n = 34 + L_loop) remaining even pin 0 (ev_56, ev_57, ev_67, ev_29_30, ev_29_31 -> 32/32 at M = 12!)
Stage 3: 16-Way Sharded M = 10 (n = 32 + L_loop) FULL UNRESTRICTED (8/8) Against ALL 1,144 Attached Exterior States!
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
OUT_JSON = EV / "sharded16_M9_M10_FULL_and_20cyc_M11FULL_M12.json"


def solve_shard(args):
    sh, M, wo, t_sh, mode_name, pulse_map, idx, timeout_ms, tag = args
    tile = [9] + list(W5_C0) + [9] + complement(W5_C0)
    s, rows, hist, full32 = build_bridge_solver(sh, tile, 48, M, wo, t_sh, timeout_ms=timeout_ms)
    if pulse_map is not None:
        jm = (wo - 1) % 12
        for t in range(48):
            s.add(rows[t][M - 1] == z.BitVecVal(pulse_map.get(t, hist[t][jm]), 5))
    ts = time.time()
    st = s.check()
    dt = time.time() - ts
    sr = {"shard": idx, "n_states": len(sh), "status": str(st), "sec": round(dt, 2)}
    if st == z.sat:
        m = s.model()
        sr["code32"] = m.eval(full32, model_completion=True).as_long()
        sr["p0"] = [m.eval(rows[0][j], model_completion=True).as_long() for j in range(M)]
        (EV / f"SAT_{tag}_M{M}_wo{wo}_tsh{t_sh}_{mode_name}_sh{idx}.json").write_text(json.dumps(sr, indent=2), encoding="utf-8")
    return sr


def run_sharded(ex, shards, tag, M, wo, t_sh, mode_name, pulse_map, timeout_ms):
    n_shards = len(shards)
    t0 = time.time()
    tasks = [(shards[i], M, wo, t_sh, mode_name, pulse_map, i, timeout_ms, tag) for i in range(n_shards)]
    shard_res = list(ex.map(solve_shard, tasks))
    wall = time.time() - t0
    sts = [r["status"] for r in shard_res]
    overall = "sat" if "sat" in sts else ("unsat" if all(x == "unsat" for x in sts) else "unknown")
    n_u, n_k, n_s = sts.count("unsat"), sts.count("unknown"), sts.count("sat")
    rec = {
        "batch_id": f"{tag}_w5_M{M}_wo{wo}_tsh{t_sh}_{mode_name}",
        "family": "w5_I0", "M": M, "wo": wo, "t_sh": t_sh, "mode": mode_name,
        "n_exterior_states": sum(len(x) for x in shards), "n_shards": n_shards,
        "status": overall, "shards_unsat": n_u, "shards_unknown": n_k, "shards_sat": n_s,
        "wall_sec": round(wall, 2), "shards": shard_res,
    }
    flag = " *** SAT HIT! ***" if overall == "sat" else ""
    print(f"  {tag:10s} M={M:2d} wo={wo} t_sh={t_sh} {mode_name:17s} -> {overall:7s} (U={n_u}/{n_shards}, K={n_k}, S={n_s}) [wall={wall:6.1f}s]{flag}", flush=True)
    with (EV / "coverage.jsonl").open("a", encoding="utf-8") as fp:
        fp.write(json.dumps({k: v for k, v in rec.items() if k != "shards"}) + "\n")
    return rec


def main():
    codes1144 = sorted(json.loads((CKPT / "attached_1144_states.json").read_text(encoding="utf-8"))["codes32"], key=lambda c: c & 0xFFFF)
    codes40 = sorted(json.loads((CKPT / "attached_40_20cycles.json").read_text(encoding="utf-8"))["codes32"], key=lambda c: c & 0xFFFF)
    sh16 = [codes1144[(i * len(codes1144)) // 16 : ((i + 1) * len(codes1144)) // 16] for i in range(16)]
    sh2 = [codes40[:20], codes40[20:]]

    results = []
    with concurrent.futures.ProcessPoolExecutor(max_workers=2) as ex:
        print("=== STAGE 1: M = 9 FULL UNRESTRICTED (ALL 1,144 STATES, 16-WAY SHARDED, 180s/shard) ===", flush=True)
        for wo in (0, 1):
            for t_sh in range(4):
                r = run_sharded(ex, sh16, "1144_FULL", 9, wo, t_sh, "FULL_UNRESTRICTED", None, 180000)
                results.append(r)
                OUT_JSON.write_text(json.dumps(results, indent=2), encoding="utf-8")

        print("\n=== STAGE 2: BOTH 20-CYCLES M = 11 FULL UNRESTRICTED + M = 12 REMAINING EVEN PIN 0 ===", flush=True)
        for wo in (0, 1):
            for t_sh in range(4):
                r = run_sharded(ex, sh2, "20CYC_2W", 11, wo, t_sh, "FULL_UNRESTRICTED", None, 240000)
                results.append(r)
                OUT_JSON.write_text(json.dumps(results, indent=2), encoding="utf-8")
        for m_name, pmap in [
            ("ev_67",    {6: 1, 7: 4}),
            ("ev_29_30", {29: 1, 30: 17}),
            ("ev_29_31", {29: 1, 31: 14}),
            ("ev_56",    {5: 17, 6: 1}),
            ("ev_57",    {5: 17, 7: 4}),
        ]:
            for t_sh in range(4):
                r = run_sharded(ex, sh2, "20CYC_2W", 12, 0, t_sh, m_name, pmap, 240000)
                results.append(r)
                OUT_JSON.write_text(json.dumps(results, indent=2), encoding="utf-8")

        print("\n=== STAGE 3: M = 10 FULL UNRESTRICTED (ALL 1,144 STATES, 16-WAY SHARDED, 180s/shard) ===", flush=True)
        for wo in (0, 1):
            for t_sh in range(4):
                r = run_sharded(ex, sh16, "1144_FULL", 10, wo, t_sh, "FULL_UNRESTRICTED", None, 180000)
                results.append(r)
                OUT_JSON.write_text(json.dumps(results, indent=2), encoding="utf-8")

    print("\nSaved evidence/sharded16_M9_M10_FULL_and_20cyc_M11FULL_M12.json!", flush=True)


if __name__ == "__main__":
    main()
