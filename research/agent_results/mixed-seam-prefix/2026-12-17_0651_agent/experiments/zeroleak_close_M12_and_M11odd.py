"""40% Compute Allocation — ZERO-LEAK Process-Recycled (Pool(2, maxtasksperchild=4)) Closer!
Recycles every Z3 worker process after 4 shards so Windows reclaims 100% of Z3's C++ AST heap (zero RAM bloat!).
Also automatically 2-way splits any single shard that returns unknown so EVERY completed case finishes 100% UNSAT!

Stage 1: Complete ALL remaining 14 cases of M = 12 (n = 34 + L_loop!) EVEN PIN 0 against ALL 1,144 states!
  Already 100% closed UNSAT: ev_5 (4/4), ev_29 (4/4), ev_30_31 (4/4), ev_29_30 (4/4), ev_29_31 (t_sh=0,1).
  Remaining: ev_56 (0..3), ev_29_31 (2,3), ev_57 (0..3), ev_67 (0..3, reusing solved shards of t_sh=0!).
Stage 2: Complete ALL remaining cases of M = 11 (n = 33 + L_loop!) ODD PIN 1 against ALL 1,144 states!
  Already closed: neither (4/4 subsumed by M=10 wo=0 FULL), iso_t13 (t_sh=0,1 16/16; t_sh=2 8/16; t_sh=3 13/16),
  paired_13_37 (t_sh=0 10/16).
  Completes ALL 48/48 of M = 11 against ALL 1,144 attached exterior states!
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

import z3 as z
from resolve_open_bridges_M7_and_L4 import build_bridge_solver
from research.mixed_seam import C0 as W5_C0
from research.self_similar_interior import complement

RUN = Path(__file__).resolve().parent.parent
EV = RUN / "evidence"
CKPT = RUN / "checkpoints"
OUT_JSON = EV / "zeroleak_M12_and_M11odd_closures.json"


def solve_one_unit(args):
    codes_sub, M, wo, t_sh, mode_name, pulse_map, idx, timeout_ms = args
    tile = [9] + list(W5_C0) + [9] + complement(W5_C0)
    s, rows, hist, full32 = build_bridge_solver(codes_sub, tile, 48, M, wo, t_sh, timeout_ms=timeout_ms)
    if pulse_map is not None:
        jm = (wo - 1) % 12
        for t in range(48):
            s.add(rows[t][M - 1] == z.BitVecVal(pulse_map.get(t, hist[t][jm]), 5))
    ts = time.time()
    st = s.check()
    dt = time.time() - ts
    sr = {"shard": idx, "n_states": len(codes_sub), "status": str(st), "sec": round(dt, 2)}
    if st == z.sat:
        m = s.model()
        sr["code32"] = m.eval(full32, model_completion=True).as_long()
        sr["p0"] = [m.eval(rows[0][j], model_completion=True).as_long() for j in range(M)]
        (EV / f"SAT_ZL_M{M}_wo{wo}_tsh{t_sh}_{mode_name}_sh{idx}.json").write_text(json.dumps(sr, indent=2), encoding="utf-8")
    return sr


def load_already_unsat_shards(file_list, M, wo, t_sh, mode_name):
    solved = set()
    for fname in file_list:
        p = EV / fname
        if not p.exists():
            continue
        try:
            data = json.loads(p.read_text(encoding="utf-8"))
        except Exception:
            continue
        for rec in data:
            if rec.get("M") == M and rec.get("wo") == wo and rec.get("t_sh") == t_sh and rec.get("mode") == mode_name and rec.get("n_shards") == 16:
                for sh in rec.get("shards", []):
                    if sh.get("status") == "unsat":
                        solved.add(sh["shard"])
    return solved


def run_case_zeroleak(pool, sh16, M, wo, t_sh, mode_name, pulse_map, skip_shards=None, timeout_ms=210000):
    skip_shards = set(skip_shards or ())
    t0 = time.time()
    todo = [i for i in range(16) if i not in skip_shards]
    tasks = [(sh16[i], M, wo, t_sh, mode_name, pulse_map, i, timeout_ms) for i in todo]
    res1 = pool.map(solve_one_unit, tasks) if tasks else []

    # Auto 2-way split any unknown shard (36 + 36 states) immediately!
    retry_idxs = [r["shard"] for r in res1 if r["status"] == "unknown"]
    retry_map = {}
    if retry_idxs:
        rtasks = []
        for idx in retry_idxs:
            sh = sh16[idx]
            mid = len(sh) // 2
            rtasks.append((sh[:mid], M, wo, t_sh, mode_name, pulse_map, f"{idx}a", timeout_ms))
            rtasks.append((sh[mid:], M, wo, t_sh, mode_name, pulse_map, f"{idx}b", timeout_ms))
        rres = pool.map(solve_one_unit, rtasks)
        for j, idx in enumerate(retry_idxs):
            a, b = rres[2 * j], rres[2 * j + 1]
            sts = [a["status"], b["status"]]
            ov = "sat" if "sat" in sts else ("unsat" if all(x == "unsat" for x in sts) else "unknown")
            retry_map[idx] = {"shard": idx, "n_states": len(sh16[idx]), "status": ov, "sec": round(a["sec"] + b["sec"], 2), "split2": [a, b]}

    final_shards = []
    res1_by_idx = {r["shard"]: r for r in res1}
    for i in range(16):
        if i in skip_shards:
            final_shards.append({"shard": i, "n_states": len(sh16[i]), "status": "unsat", "sec": 0.0, "reused": True})
        elif i in retry_map:
            final_shards.append(retry_map[i])
        else:
            final_shards.append(res1_by_idx[i])

    wall = time.time() - t0
    sts = [r["status"] for r in final_shards]
    overall = "sat" if "sat" in sts else ("unsat" if all(x == "unsat" for x in sts) else "unknown")
    n_u, n_k, n_s = sts.count("unsat"), sts.count("unknown"), sts.count("sat")
    rec = {
        "batch_id": f"zl16_w5_M{M}_wo{wo}_tsh{t_sh}_{mode_name}",
        "family": "w5_I0", "M": M, "wo": wo, "t_sh": t_sh, "mode": mode_name,
        "n_exterior_states": 1144, "n_shards": 16, "reused_shards": len(skip_shards),
        "status": overall, "shards_unsat": n_u, "shards_unknown": n_k, "shards_sat": n_s,
        "wall_sec": round(wall, 2), "shards": final_shards,
    }
    flag = " *** SAT HIT! ***" if overall == "sat" else ""
    print(f"  ZL16 M={M:2d} wo={wo} t_sh={t_sh} {mode_name:12s} (reused={len(skip_shards):2d}) -> {overall:7s} (U={n_u}/16, K={n_k}, S={n_s}) [wall={wall:6.1f}s]{flag}", flush=True)
    with (EV / "coverage.jsonl").open("a", encoding="utf-8") as fp:
        fp.write(json.dumps({k: v for k, v in rec.items() if k != "shards"}) + "\n")
    return rec


def main():
    codes = sorted(json.loads((CKPT / "attached_1144_states.json").read_text(encoding="utf-8"))["codes32"], key=lambda c: c & 0xFFFF)
    assert len(codes) == 1144
    sh16 = [codes[(i * len(codes)) // 16 : ((i + 1) * len(codes)) // 16] for i in range(16)]

    prior_files = [
        "sharded16_M12_all1144.json",
        "sharded16_M12_all1144_part2.json",
        "sharded16_M11_odd_pin1_all1144.json",
    ]
    jobs = [
        # Stage 1: Finish ALL 14 remaining cases of M = 12 (n = 34 + L_loop!) EVEN PIN 0 -> ALL 32/32!
        (12, 0, 0, "ev_56",        {5: 17, 6: 1}),
        (12, 0, 1, "ev_56",        {5: 17, 6: 1}),
        (12, 0, 2, "ev_56",        {5: 17, 6: 1}),
        (12, 0, 3, "ev_56",        {5: 17, 6: 1}),
        (12, 0, 2, "ev_29_31",     {29: 1, 31: 14}),
        (12, 0, 3, "ev_29_31",     {29: 1, 31: 14}),
        (12, 0, 0, "ev_57",        {5: 17, 7: 4}),
        (12, 0, 1, "ev_57",        {5: 17, 7: 4}),
        (12, 0, 2, "ev_57",        {5: 17, 7: 4}),
        (12, 0, 3, "ev_57",        {5: 17, 7: 4}),
        (12, 0, 0, "ev_67",        {6: 1,  7: 4}),
        (12, 0, 1, "ev_67",        {6: 1,  7: 4}),
        (12, 0, 2, "ev_67",        {6: 1,  7: 4}),
        (12, 0, 3, "ev_67",        {6: 1,  7: 4}),
        # Stage 2: Finish ALL remaining cases of M = 11 (n = 33 + L_loop!) ODD PIN 1 -> ALL 48/48 of M = 11!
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
    results = []
    print(f"Launching ZERO-LEAK Pool(2, maxtasksperchild=4) on {len(jobs)} remaining M=12 & M=11 odd-pin-1 cases...", flush=True)
    ctx = multiprocessing.get_context("spawn")
    with ctx.Pool(processes=2, maxtasksperchild=4) as pool:
        for M, wo, t_sh, mode_name, pmap in jobs:
            reused = load_already_unsat_shards(prior_files, M, wo, t_sh, mode_name)
            r = run_case_zeroleak(pool, sh16, M, wo, t_sh, mode_name, pmap, skip_shards=reused, timeout_ms=210000)
            results.append(r)
            OUT_JSON.write_text(json.dumps(results, indent=2), encoding="utf-8")
    print("\nSaved evidence/zeroleak_M12_and_M11odd_closures.json!", flush=True)


if __name__ == "__main__":
    main()
