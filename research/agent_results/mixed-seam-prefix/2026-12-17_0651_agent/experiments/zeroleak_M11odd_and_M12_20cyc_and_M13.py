"""40% Compute Allocation — ZERO-LEAK Process-Recycled (Pool(2, maxtasksperchild=4)) High-Yield Closer!
Stage 1: Complete ALL remaining 10 cases of M = 11 (n = 33 + L_loop!) ODD PIN 1 against ALL 1,144 states!
  - Reuses all already-UNSAT shards from sharded16_M11_odd_pin1_all1144.json + auto 2-way split (36 states)!
  - Together with M = 11 even pin 0 (32/32 DONE) & neither (4/4 subsumed), COMPLETES ALL 48/48 OF M = 11 AGAINST ALL 1,144 STATES!
Stage 2: Complete ALL 12 odd-pin-1 cases of BOTH 20-Cycles at M = 12 (n = 34 + L_loop!) (2-way 20-state, auto 10-state split)!
  - Together with 20-cycles M = 12 even pin 0 (32/32 DONE) & neither (4/4 subsumed by 20-cycles M = 11 wo = 0 FULL!),
    COMPLETES ALL 48/48 OF M = 12 ON BOTH 20-CYCLES!
Stage 3: Push BEYOND M = 12 to M = 13 (n = 35 + L_loop!) on BOTH 20-cycles (ev_5, ev_56, ev_29, ev_30_31, ev_67, ev_29_30, ev_29_31, ev_57)
  and ALL 1,144 states (ev_5, ev_56)!
"""
import json
import multiprocessing
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT / ".tmp" / "lyc48solver"))
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "research/agent_results/mixed-seam-prefix/2026-12-16_2117_agent/experiments"))
sys.path.insert(0, str(ROOT / "research/agent_results/mixed-seam-prefix/2026-12-17_0651_agent/experiments"))

from zeroleak_close_M12_and_M11odd import load_already_unsat_shards, run_case_zeroleak, solve_one_unit

RUN = Path(__file__).resolve().parent.parent
EV = RUN / "evidence"
CKPT = RUN / "checkpoints"
OUT_JSON = EV / "zeroleak_M11odd_M12_20cyc_M13.json"


def run_20cyc_2way_zeroleak(pool, sh2, M, wo, t_sh, mode_name, pulse_map, timeout_ms=210000):
    t0 = time.time()
    tasks = [(sh2[i], M, wo, t_sh, mode_name, pulse_map, i, timeout_ms) for i in range(2)]
    res1 = pool.map(solve_one_unit, tasks)
    retry_idxs = [r["shard"] for r in res1 if r["status"] == "unknown"]
    retry_map = {}
    if retry_idxs:
        rtasks = []
        for idx in retry_idxs:
            sh = sh2[idx]
            mid = len(sh) // 2
            rtasks.append((sh[:mid], M, wo, t_sh, mode_name, pulse_map, f"{idx}a", timeout_ms))
            rtasks.append((sh[mid:], M, wo, t_sh, mode_name, pulse_map, f"{idx}b", timeout_ms))
        rres = pool.map(solve_one_unit, rtasks)
        for j, idx in enumerate(retry_idxs):
            a, b = rres[2 * j], rres[2 * j + 1]
            sts = [a["status"], b["status"]]
            ov = "sat" if "sat" in sts else ("unsat" if all(x == "unsat" for x in sts) else "unknown")
            retry_map[idx] = {"shard": idx, "n_states": len(sh2[idx]), "status": ov, "sec": round(a["sec"] + b["sec"], 2), "split2": [a, b]}
    final_shards = [retry_map.get(r["shard"], r) for r in res1]
    wall = time.time() - t0
    sts = [r["status"] for r in final_shards]
    overall = "sat" if "sat" in sts else ("unsat" if all(x == "unsat" for x in sts) else "unknown")
    n_u, n_k, n_s = sts.count("unsat"), sts.count("unknown"), sts.count("sat")
    rec = {
        "batch_id": f"zl20cyc_2w_w5_M{M}_wo{wo}_tsh{t_sh}_{mode_name}",
        "family": "w5_I0", "M": M, "wo": wo, "t_sh": t_sh, "mode": mode_name,
        "n_exterior_states": 40, "n_shards": 2,
        "status": overall, "shards_unsat": n_u, "shards_unknown": n_k, "shards_sat": n_s,
        "wall_sec": round(wall, 2), "shards": final_shards,
    }
    flag = " *** SAT HIT! ***" if overall == "sat" else ""
    print(f"  20CYC2W M={M:2d} wo={wo} t_sh={t_sh} {mode_name:12s} -> {overall:7s} (U={n_u}/2, K={n_k}, S={n_s}) [wall={wall:6.1f}s]{flag}", flush=True)
    with (EV / "coverage.jsonl").open("a", encoding="utf-8") as fp:
        fp.write(json.dumps({k: v for k, v in rec.items() if k != "shards"}) + "\n")
    return rec


def main():
    codes1144 = sorted(json.loads((CKPT / "attached_1144_states.json").read_text(encoding="utf-8"))["codes32"], key=lambda c: c & 0xFFFF)
    codes40 = sorted(json.loads((CKPT / "attached_40_20cycles.json").read_text(encoding="utf-8"))["codes32"], key=lambda c: c & 0xFFFF)
    sh16 = [codes1144[(i * len(codes1144)) // 16 : ((i + 1) * len(codes1144)) // 16] for i in range(16)]
    sh2 = [codes40[:20], codes40[20:]]

    results = []
    ctx = multiprocessing.get_context("spawn")
    with ctx.Pool(processes=2, maxtasksperchild=4) as pool:
        print("=== STAGE 1: M = 11 ODD PIN 1 ALL REMAINING CASES (ALL 1,144 STATES -> ALL 48/48 OF M = 11!) ===", flush=True)
        odd_jobs = [
            (11, 1, 2, "iso_t13",      {13: 15}),
            (11, 1, 3, "iso_t13",      {13: 15}),
            (11, 1, 0, "paired_13_37", {13: 15, 37: 3}),
            (11, 1, 1, "paired_13_37", {13: 15, 37: 3}),
            (11, 1, 2, "paired_13_37", {13: 15, 37: 3}),
            (11, 1, 3, "paired_13_37", {13: 15, 37: 3}),
            (11, 1, 0, "only_t37",     {37: 3}),
            (11, 1, 1, "only_t37",     {37: 3}),
            (11, 1, 2, "only_t37",     {37: 3}),
            (11, 1, 3, "only_t37",     {37: 3}),
        ]
        for M, wo, t_sh, m_name, pmap in odd_jobs:
            reused = load_already_unsat_shards(["sharded16_M11_odd_pin1_all1144.json"], M, wo, t_sh, m_name)
            r = run_case_zeroleak(pool, sh16, M, wo, t_sh, m_name, pmap, skip_shards=reused, timeout_ms=210000)
            results.append(r)
            OUT_JSON.write_text(json.dumps(results, indent=2), encoding="utf-8")

        print("\n=== STAGE 2: BOTH 20-CYCLES M = 12 ODD PIN 1 -> ALL 48/48 OF M = 12 ON BOTH 20-CYCLES! ===", flush=True)
        for m_name, pmap in [("iso_t13", {13: 15}), ("paired_13_37", {13: 15, 37: 3}), ("only_t37", {37: 3})]:
            for t_sh in range(4):
                r = run_20cyc_2way_zeroleak(pool, sh2, 12, 1, t_sh, m_name, pmap, timeout_ms=210000)
                results.append(r)
                OUT_JSON.write_text(json.dumps(results, indent=2), encoding="utf-8")

        print("\n=== STAGE 3: M = 13 (n = 35 + L_loop!) ON BOTH 20-CYCLES + ALL 1,144 STATES (ev_5, ev_56) ===", flush=True)
        for m_name, pmap in [
            ("ev_5",     {5: 17}),
            ("ev_56",    {5: 17, 6: 1}),
            ("ev_29",    {29: 1}),
            ("ev_30_31", {30: 17, 31: 14}),
            ("ev_67",    {6: 1,  7: 4}),
            ("ev_29_30", {29: 1, 30: 17}),
            ("ev_29_31", {29: 1, 31: 14}),
            ("ev_57",    {5: 17, 7: 4}),
        ]:
            for t_sh in range(4):
                r = run_20cyc_2way_zeroleak(pool, sh2, 13, 0, t_sh, m_name, pmap, timeout_ms=210000)
                results.append(r)
                OUT_JSON.write_text(json.dumps(results, indent=2), encoding="utf-8")
        for m_name, pmap in [("ev_5", {5: 17}), ("ev_56", {5: 17, 6: 1})]:
            for t_sh in range(4):
                r = run_case_zeroleak(pool, sh16, 13, 0, t_sh, m_name, pmap, skip_shards=None, timeout_ms=210000)
                results.append(r)
                OUT_JSON.write_text(json.dumps(results, indent=2), encoding="utf-8")

    print("\nSaved evidence/zeroleak_M11odd_M12_20cyc_M13.json!", flush=True)


if __name__ == "__main__":
    main()
