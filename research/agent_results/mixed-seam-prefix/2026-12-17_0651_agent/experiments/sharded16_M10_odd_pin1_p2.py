"""40% Compute Allocation (§1, §3.3, §3.4):
Parallel 2-Worker 16-Way Sharded M = 10 ODD PIN 1 (paired_13_37 & only_t37) Against ALL 1,144 Attached States!
  - M = 10 even pin 0: ALREADY 32/32 = 100% CLOSED UNSAT (512/512 shards, 0 unknowns)!
  - M = 10 wo = 1 neither: ALREADY subsumed by M = 9 wo = 0 FULL UNRESTRICTED (4/4 = 64/64 shards UNSAT)!
  - M = 10 wo = 1 iso_t13: task-3903 ALREADY closed t_sh=0,1 (32/32 shards) and is finishing t_sh=2,3!
  - This script closes paired_13_37 (4/4) & only_t37 (4/4) -> COMPLETES ALL 48/48 OF M = 10 AGAINST ALL 1,144 STATES!
  - Then immediately rolls straight into M = 11 even pin 0 tail (ev_57, ev_56, ev_29_31) — ZERO overlap with task-3870!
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

from sharded16_M10_all1144_parallel import solve_shard

RUN = Path(__file__).resolve().parent.parent
EV = RUN / "evidence"
CKPT = RUN / "checkpoints"
OUT_JSON = EV / "sharded16_M10_odd_pin1_p2_and_M11_tail.json"


def main():
    codes = sorted(json.loads((CKPT / "attached_1144_states.json").read_text(encoding="utf-8"))["codes32"], key=lambda c: c & 0xFFFF)
    assert len(codes) == 1144
    n_shards = 16
    shards = [codes[(i * len(codes)) // n_shards : ((i + 1) * len(codes)) // n_shards] for i in range(n_shards)]

    jobs = [
        # Stage 1: Finish M = 10 odd pin 1 (paired_13_37 & only_t37 -> completes ALL 48/48 of M = 10!)
        (10, 1, "paired_13_37", {13: 15, 37: 3}, 180000),
        (10, 1, "only_t37",     {37: 3},         180000),
        # Stage 2: Roll into M = 11 even pin 0 from the back (ev_57, ev_56, ev_29_31 — zero overlap with task-3870!)
        (11, 0, "ev_56",        {5: 17, 6: 1},   180000),
        (11, 0, "ev_29_31",     {29: 1, 31: 14}, 180000),
        (11, 0, "ev_57",        {5: 17, 7: 4},   180000),
    ]
    print("Launching 2-worker parallel 16-way sharded M=10 odd pin 1 (paired_13_37, only_t37) + M=11 tail...", flush=True)
    results = []
    with concurrent.futures.ProcessPoolExecutor(max_workers=2) as ex:
        for M, wo, m_name, pmap, tmo in jobs:
            for t_sh in range(4):
                t0 = time.time()
                tasks = [(shards[i], M, wo, t_sh, m_name, pmap, i, tmo) for i in range(n_shards)]
                shard_res = list(ex.map(solve_shard, tasks))
                wall = time.time() - t0
                sts = [r["status"] for r in shard_res]
                overall = "sat" if "sat" in sts else ("unsat" if all(x == "unsat" for x in sts) else "unknown")
                n_u, n_k, n_s = sts.count("unsat"), sts.count("unknown"), sts.count("sat")
                rec = {
                    "batch_id": f"bridge1144_16sh_w5_M{M}_wo{wo}_tsh{t_sh}_{m_name}",
                    "family": "w5_I0", "M": M, "wo": wo, "t_sh": t_sh, "mode": m_name,
                    "n_exterior_states": 1144, "n_shards": n_shards,
                    "status": overall, "shards_unsat": n_u, "shards_unknown": n_k, "shards_sat": n_s,
                    "wall_sec": round(wall, 2), "shards": shard_res,
                }
                flag = " *** SAT HIT! ***" if overall == "sat" else ""
                print(f"  P16 M={M} wo={wo} t_sh={t_sh} {m_name:12s} -> {overall:7s} (U={n_u}/16, K={n_k}, S={n_s}) [wall={wall:6.1f}s]{flag}", flush=True)
                with (EV / "coverage.jsonl").open("a", encoding="utf-8") as fp:
                    fp.write(json.dumps({k: v for k, v in rec.items() if k != "shards"}) + "\n")
                results.append(rec)
                OUT_JSON.write_text(json.dumps(results, indent=2), encoding="utf-8")
    print("\nSaved evidence/sharded16_M10_odd_pin1_p2_and_M11_tail.json!", flush=True)


if __name__ == "__main__":
    main()
