"""40%/25% Compute Allocation (2 workers, gc.collect() after every solve for low RAM!):
Stage 0: Close the FINAL 2 stray shards (sh 5 & sh 7, 2-way split each = 4 x 36-state sub-shards) of
  M = 10 wo = 1 t_sh = 3 FULL_UNRESTRICTED -> COMPLETES M = 0..10 (n <= 32 + L_loop) FULL UNRESTRICTED
  ALL 88/88 = 100% UNSAT (ZERO pulse restrictions, ZERO unknowns!) AGAINST ALL 1,144 ATTACHED STATES!!
Stage 1: 16-Way car16-Sorted Sharded M = 11 (n = 33 + L_loop!) FULL UNRESTRICTED (ZERO pulse restrictions!)
  Against ALL 1,144 Attached Exterior States (71-72 states/shard, 240s/shard, 2 workers)!
Stage 2: 4-Way Sharded (10 states/shard) BOTH 20-Cycles (Exterior(0) + Exterior(2) = 40 states)
  at M = 12 (n = 34 + L_loop!) FULL UNRESTRICTED (8/8, ZERO pulse restrictions!, 240s/shard)!
"""
import concurrent.futures
import gc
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
OUT_JSON = EV / "sharded16_M11_FULL_and_20cyc_M12FULL.json"


def solve_shard_gc(args):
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
    del s, rows, hist, full32
    gc.collect()
    return sr


def run_sharded_gc(ex, shards, tag, M, wo, t_sh, mode_name, pulse_map, timeout_ms):
    n_shards = len(shards)
    t0 = time.time()
    tasks = [(shards[i], M, wo, t_sh, mode_name, pulse_map, i, timeout_ms, tag) for i in range(n_shards)]
    shard_res = list(ex.map(solve_shard_gc, tasks))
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
    print(f"  {tag:12s} M={M:2d} wo={wo} t_sh={t_sh} {mode_name:17s} -> {overall:7s} (U={n_u}/{n_shards}, K={n_k}, S={n_s}) [wall={wall:6.1f}s]{flag}", flush=True)
    with (EV / "coverage.jsonl").open("a", encoding="utf-8") as fp:
        fp.write(json.dumps({k: v for k, v in rec.items() if k != "shards"}) + "\n")
    return rec


def main():
    codes1144 = sorted(json.loads((CKPT / "attached_1144_states.json").read_text(encoding="utf-8"))["codes32"], key=lambda c: c & 0xFFFF)
    codes40 = sorted(json.loads((CKPT / "attached_40_20cycles.json").read_text(encoding="utf-8"))["codes32"], key=lambda c: c & 0xFFFF)
    assert len(codes1144) == 1144 and len(codes40) == 40
    sh16 = [codes1144[(i * len(codes1144)) // 16 : ((i + 1) * len(codes1144)) // 16] for i in range(16)]
    sh4 = [codes40[i * 10 : (i + 1) * 10] for i in range(4)]

    results = []
    with concurrent.futures.ProcessPoolExecutor(max_workers=2) as ex:
        print("=== STAGE 0: CLOSE FINAL 2 SHARDS (sh 5, sh 7) OF M = 10 wo = 1 t_sh = 3 FULL UNRESTRICTED ===", flush=True)
        for sh_idx in (5, 7):
            sh = sh16[sh_idx]
            subs = [sh[: len(sh) // 2], sh[len(sh) // 2 :]]
            r = run_sharded_gc(ex, subs, f"M10F_sh{sh_idx}", 10, 1, 3, "FULL_UNRESTRICTED", None, 240000)
            results.append(r)
            OUT_JSON.write_text(json.dumps(results, indent=2), encoding="utf-8")

        print("\n=== STAGE 1: M = 11 FULL UNRESTRICTED (ALL 1,144 STATES, 16-WAY SHARDED, 240s/shard) ===", flush=True)
        for wo in (0, 1):
            for t_sh in range(4):
                r = run_sharded_gc(ex, sh16, "1144_FULL", 11, wo, t_sh, "FULL_UNRESTRICTED", None, 240000)
                results.append(r)
                OUT_JSON.write_text(json.dumps(results, indent=2), encoding="utf-8")

        print("\n=== STAGE 2: BOTH 20-CYCLES M = 12 FULL UNRESTRICTED (4-WAY SHARDED, 10 states/shard, 240s/shard) ===", flush=True)
        for wo in (0, 1):
            for t_sh in range(4):
                r = run_sharded_gc(ex, sh4, "20CYC_4W", 12, wo, t_sh, "FULL_UNRESTRICTED", None, 240000)
                results.append(r)
                OUT_JSON.write_text(json.dumps(results, indent=2), encoding="utf-8")

    print("\nSaved evidence/sharded16_M11_FULL_and_20cyc_M12FULL.json!", flush=True)


if __name__ == "__main__":
    main()
