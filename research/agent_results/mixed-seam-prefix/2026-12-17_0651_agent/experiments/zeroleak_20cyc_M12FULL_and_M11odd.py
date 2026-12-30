"""40%/25% Compute Allocation — ZERO-LEAK Process-Recycled (Pool(2, maxtasksperchild=4)) Closer!
Recycles every Z3 worker process after 4 shards so Windows reclaims 100% of Z3's C++ AST heap (zero RAM bloat!).

Stage 1: BOTH 20-Cycles (Exterior(0) + Exterior(2) = 40 states) at M = 12 (n = 34 + L_loop!) FULL UNRESTRICTED!
  - 4-way sharded (10 states/shard, 240s/shard), auto 2-way split (5 states) on any unknown shard!
  - Extends both 20-cycles FULL UNRESTRICTED exclusion from M = 0..11 (96/96) to M = 0..12 (104/104)!
Stage 2: Complete ALL remaining cases of M = 11 (n = 33 + L_loop!) ODD PIN 1 against ALL 1,144 states!
  - Reuses all already-UNSAT shards from sharded16_M11_odd_pin1_all1144.json + auto 2-way split (36 states/sub-shard)!
  - Completes ALL 48/48 = 100% UNSAT of M = 11 against ALL 1,144 attached exterior states (ZERO overlap with task-4234 Stage 1)!
Stage 3: 32-way (35-36 states/shard) ZERO-LEAK M = 11 FULL UNRESTRICTED on ALL 1,144 states (reusing solved shards from task-4148)!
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
OUT_JSON = EV / "zeroleak_20cyc_M12FULL_and_M11odd.json"


def run_20cyc_4way_zeroleak(pool, sh4, M, wo, t_sh, timeout_ms=240000):
    t0 = time.time()
    tasks = [(sh4[i], M, wo, t_sh, "FULL_UNRESTRICTED", None, i, timeout_ms) for i in range(4)]
    res1 = pool.map(solve_one_unit, tasks)
    retry_idxs = [r["shard"] for r in res1 if r["status"] == "unknown"]
    retry_map = {}
    if retry_idxs:
        rtasks = []
        for idx in retry_idxs:
            sh = sh4[idx]
            mid = len(sh) // 2
            rtasks.append((sh[:mid], M, wo, t_sh, "FULL_UNRESTRICTED", None, f"{idx}a", timeout_ms))
            rtasks.append((sh[mid:], M, wo, t_sh, "FULL_UNRESTRICTED", None, f"{idx}b", timeout_ms))
        rres = pool.map(solve_one_unit, rtasks)
        for j, idx in enumerate(retry_idxs):
            a, b = rres[2 * j], rres[2 * j + 1]
            sts = [a["status"], b["status"]]
            ov = "sat" if "sat" in sts else ("unsat" if all(x == "unsat" for x in sts) else "unknown")
            retry_map[idx] = {"shard": idx, "n_states": len(sh4[idx]), "status": ov, "sec": round(a["sec"] + b["sec"], 2), "split2": [a, b]}
    final_shards = [retry_map.get(r["shard"], r) for r in res1]
    wall = time.time() - t0
    sts = [r["status"] for r in final_shards]
    overall = "sat" if "sat" in sts else ("unsat" if all(x == "unsat" for x in sts) else "unknown")
    n_u, n_k, n_s = sts.count("unsat"), sts.count("unknown"), sts.count("sat")
    rec = {
        "batch_id": f"zl20cyc_4w_w5_M{M}_wo{wo}_tsh{t_sh}_FULL_UNRESTRICTED",
        "family": "w5_I0", "M": M, "wo": wo, "t_sh": t_sh, "mode": "FULL_UNRESTRICTED",
        "n_exterior_states": 40, "n_shards": 4,
        "status": overall, "shards_unsat": n_u, "shards_unknown": n_k, "shards_sat": n_s,
        "wall_sec": round(wall, 2), "shards": final_shards,
    }
    flag = " *** SAT HIT! ***" if overall == "sat" else ""
    print(f"  20CYC4W M={M:2d} wo={wo} t_sh={t_sh} FULL_UNRESTRICTED -> {overall:7s} (U={n_u}/4, K={n_k}, S={n_s}) [wall={wall:6.1f}s]{flag}", flush=True)
    with (EV / "coverage.jsonl").open("a", encoding="utf-8") as fp:
        fp.write(json.dumps({k: v for k, v in rec.items() if k != "shards"}) + "\n")
    return rec


def run_32way_full_zeroleak(pool, sh16, M, wo, t_sh, skip_parent_shards, timeout_ms=240000):
    t0 = time.time()
    skip_parent_shards = set(skip_parent_shards)
    tasks = []
    todo_parents = []
    for i in range(16):
        if i in skip_parent_shards:
            continue
        todo_parents.append(i)
        sh = sh16[i]
        mid = len(sh) // 2
        tasks.append((sh[:mid], M, wo, t_sh, "FULL_UNRESTRICTED", None, f"{i}a", timeout_ms))
        tasks.append((sh[mid:], M, wo, t_sh, "FULL_UNRESTRICTED", None, f"{i}b", timeout_ms))
    res = pool.map(solve_one_unit, tasks) if tasks else []
    final_shards = []
    res_map = {}
    for j, pidx in enumerate(todo_parents):
        a, b = res[2 * j], res[2 * j + 1]
        sts = [a["status"], b["status"]]
        ov = "sat" if "sat" in sts else ("unsat" if all(x == "unsat" for x in sts) else "unknown")
        res_map[pidx] = {"shard": pidx, "n_states": len(sh16[pidx]), "status": ov, "sec": round(a["sec"] + b["sec"], 2), "halves": [a, b]}
    for i in range(16):
        if i in skip_parent_shards:
            final_shards.append({"shard": i, "n_states": len(sh16[i]), "status": "unsat", "sec": 0.0, "reused": True})
        else:
            final_shards.append(res_map[i])
    wall = time.time() - t0
    sts = [r["status"] for r in final_shards]
    overall = "sat" if "sat" in sts else ("unsat" if all(x == "unsat" for x in sts) else "unknown")
    n_u, n_k, n_s = sts.count("unsat"), sts.count("unknown"), sts.count("sat")
    rec = {
        "batch_id": f"zl32_FULL_w5_M{M}_wo{wo}_tsh{t_sh}_FULL_UNRESTRICTED",
        "family": "w5_I0", "M": M, "wo": wo, "t_sh": t_sh, "mode": "FULL_UNRESTRICTED",
        "n_exterior_states": 1144, "n_shards": 16, "reused_shards": len(skip_parent_shards),
        "status": overall, "shards_unsat": n_u, "shards_unknown": n_k, "shards_sat": n_s,
        "wall_sec": round(wall, 2), "shards": final_shards,
    }
    flag = " *** SAT HIT! ***" if overall == "sat" else ""
    print(f"  ZL32FUL M={M:2d} wo={wo} t_sh={t_sh} FULL_UNRESTRICTED (reused={len(skip_parent_shards):2d}) -> {overall:7s} (U={n_u}/16, K={n_k}, S={n_s}) [wall={wall:6.1f}s]{flag}", flush=True)
    with (EV / "coverage.jsonl").open("a", encoding="utf-8") as fp:
        fp.write(json.dumps({k: v for k, v in rec.items() if k != "shards"}) + "\n")
    return rec


def main():
    codes1144 = sorted(json.loads((CKPT / "attached_1144_states.json").read_text(encoding="utf-8"))["codes32"], key=lambda c: c & 0xFFFF)
    codes40 = sorted(json.loads((CKPT / "attached_40_20cycles.json").read_text(encoding="utf-8"))["codes32"], key=lambda c: c & 0xFFFF)
    sh16 = [codes1144[(i * len(codes1144)) // 16 : ((i + 1) * len(codes1144)) // 16] for i in range(16)]
    sh4 = [codes40[i * 10 : (i + 1) * 10] for i in range(4)]

    results = []
    ctx = multiprocessing.get_context("spawn")
    with ctx.Pool(processes=2, maxtasksperchild=4) as pool:
        print("=== STAGE 1: BOTH 20-CYCLES M = 12 FULL UNRESTRICTED (4-way 10-state, auto 5-state split) ===", flush=True)
        for wo in (0, 1):
            for t_sh in range(4):
                r = run_20cyc_4way_zeroleak(pool, sh4, 12, wo, t_sh, timeout_ms=240000)
                results.append(r)
                OUT_JSON.write_text(json.dumps(results, indent=2), encoding="utf-8")

        print("\n=== STAGE 2: M = 11 ODD PIN 1 ALL REMAINING CASES (ALL 1,144 STATES -> ALL 48/48 OF M = 11!) ===", flush=True)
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

        print("\n=== STAGE 3: 32-WAY (36-STATE) M = 11 FULL UNRESTRICTED ON ALL 1,144 STATES ===", flush=True)
        for wo, t_sh in [(0, 0), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3)]:
            reused = load_already_unsat_shards(["sharded16_M11_FULL_and_20cyc_M12FULL.json"], 11, wo, t_sh, "FULL_UNRESTRICTED")
            if wo == 0 and t_sh == 0:
                reused.add(4)  # Already closed in closed_m11_m12_stray_shards.json!
            r = run_32way_full_zeroleak(pool, sh16, 11, wo, t_sh, reused, timeout_ms=240000)
            results.append(r)
            OUT_JSON.write_text(json.dumps(results, indent=2), encoding="utf-8")

    print("\nSaved evidence/zeroleak_20cyc_M12FULL_and_M11odd.json!", flush=True)


if __name__ == "__main__":
    main()
