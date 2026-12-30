"""40% Compute Allocation (§1, §3.3, §3.4):
16-Way car16-Sorted Sharded Bridges at M = 10 (n = 32) Against ALL 1,144 Attached Exterior States (~72 states/shard)!
Recall:
  - M = 0..8 FULL UNRESTRICTED (all 1,144 states): 100% CLOSED UNSAT (72/72, 0 unknowns)!
  - M = 9 ALL 48/48 structured profiles (all 1,144 states): 100% CLOSED UNSAT (48/48, 0 unknowns)!
  - M = 10 even pin 0 on BOTH 20-cycles (40 states): 100% CLOSED UNSAT (32/32 in 27-73s each)!
Now we push M = 10 (n = 32) against ALL 1,144 attached exterior states using 16-way car16-sorted sharding
(71-72 states/shard, 120s/shard), starting with the fastest even-pin-0 profiles (ev_5, ev_29, ev_29_30, ev_56, ...)!
"""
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
OUT_JSON = EV / "sharded16_M10_all1144.json"


def run_case_16way(codes, M, wo, t_sh, mode_name, pulse_map, timeout_ms=120000):
    tile = [9] + list(W5_C0) + [9] + complement(W5_C0)
    n_shards = 16
    shards = [codes[(i * len(codes)) // n_shards : ((i + 1) * len(codes)) // n_shards] for i in range(n_shards)]
    t0 = time.time()
    shard_res = []
    for i, sh in enumerate(shards):
        s, rows, hist, full32 = build_bridge_solver(sh, tile, 48, M, wo, t_sh, timeout_ms=timeout_ms)
        if pulse_map is not None:
            jm = (wo - 1) % 12
            for t in range(48):
                s.add(rows[t][M - 1] == z.BitVecVal(pulse_map.get(t, hist[t][jm]), 5))
        ts = time.time()
        st = s.check()
        dt = time.time() - ts
        sr = {"shard": i, "n_states": len(sh), "status": str(st), "sec": round(dt, 2)}
        if st == z.sat:
            m = s.model()
            sr["code32"] = m.eval(full32, model_completion=True).as_long()
            sr["p0"] = [m.eval(rows[0][j], model_completion=True).as_long() for j in range(M)]
            (EV / f"SAT_bridge1144_16sh_M{M}_wo{wo}_tsh{t_sh}_{mode_name}_sh{i}.json").write_text(json.dumps(sr, indent=2), encoding="utf-8")
        shard_res.append(sr)
        if st == z.sat:
            break
    wall = time.time() - t0
    sts = [r["status"] for r in shard_res]
    overall = "sat" if "sat" in sts else ("unsat" if len(sts) == n_shards and all(x == "unsat" for x in sts) else "unknown")
    n_u, n_k, n_s = sts.count("unsat"), sts.count("unknown"), sts.count("sat")
    rec = {
        "batch_id": f"bridge1144_16sh_w5_M{M}_wo{wo}_tsh{t_sh}_{mode_name}",
        "family": "w5_I0", "M": M, "wo": wo, "t_sh": t_sh, "mode": mode_name,
        "n_exterior_states": 1144, "n_shards": n_shards,
        "status": overall, "shards_unsat": n_u, "shards_unknown": n_k, "shards_sat": n_s,
        "wall_sec": round(wall, 2), "shards": shard_res,
    }
    flag = " *** SAT HIT! ***" if overall == "sat" else ""
    print(f"  1144_16SH M={M} wo={wo} t_sh={t_sh} {mode_name:12s} -> {overall:7s} (U={n_u}/16, K={n_k}, S={n_s}) [wall={wall:6.1f}s]{flag}", flush=True)
    with (EV / "coverage.jsonl").open("a", encoding="utf-8") as fp:
        fp.write(json.dumps({k: v for k, v in rec.items() if k != "shards"}) + "\n")
    return rec


def main():
    codes = sorted(json.loads((CKPT / "attached_1144_states.json").read_text(encoding="utf-8"))["codes32"], key=lambda c: c & 0xFFFF)
    assert len(codes) == 1144
    modes = [
        (0, "ev_5",     {5: 17}),
        (0, "ev_29",    {29: 1}),
        (0, "ev_29_30", {29: 1, 30: 17}),
        (0, "ev_56",    {5: 17, 6: 1}),
        (0, "ev_67",    {6: 1,  7: 4}),
        (0, "ev_57",    {5: 17, 7: 4}),
        (0, "ev_29_31", {29: 1, 31: 14}),
        (0, "ev_30_31", {30: 17, 31: 14}),
        (1, "iso_t13",  {13: 15}),
    ]
    print(f"Launching 16-way sharded M=10 (n=32) against ALL 1,144 attached states (71-72 states/shard, 120s/shard)...", flush=True)
    results = []
    for wo, m_name, pmap in modes:
        for t_sh in range(4):
            rec = run_case_16way(codes, 10, wo, t_sh, m_name, pmap, timeout_ms=120000)
            results.append(rec)
            OUT_JSON.write_text(json.dumps(results, indent=2), encoding="utf-8")
    print("\nSaved evidence/sharded16_M10_all1144.json!", flush=True)


if __name__ == "__main__":
    main()
