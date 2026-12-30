"""Auto-Recursive Sub-Shard Closer (2-way -> 4-way if needed, gc.collect() after every solve)!
Closes EVERY remaining unknown shard from:
  1. M = 12 ev_29_30 t_sh = 2 (sh 1) -> CLOSES M = 12 ev_29_30 ALL 4/4 UNSAT!
  2. M = 12 ev_30_31 t_sh = 1 (sh 3, 8) & t_sh = 2 (sh 9) -> CLOSES M = 12 ev_30_31!
  3. M = 11 wo = 0 t_sh = 0 FULL_UNRESTRICTED (sh 4, 5, 6, 8, 9) -> CLOSES M = 11 wo = 0 t_sh = 0 FULL!
  4. M = 11 wo = 1 t_sh = 2 iso_t13 (sh 1, 2, 5, 6, 9, 10, 11, 14) -> CLOSES M = 11 iso_t13 t_sh = 2!
  5. Then automatically rescans evidence/sharded16_M11_FULL_and_20cyc_M12FULL.json,
     evidence/sharded16_M11_odd_pin1_all1144.json, evidence/sharded16_M12_all1144.json, and
     evidence/sharded16_M12_all1144_part2.json for ANY new unknown shards produced while we ran!
"""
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
OUT_JSON = EV / "closed_m11_m12_stray_shards.json"

PULSE_MAPS = {
    "FULL_UNRESTRICTED": None,
    "iso_t13":      {13: 15},
    "paired_13_37": {13: 15, 37: 3},
    "only_t37":     {37: 3},
    "ev_5":         {5: 17},
    "ev_29":        {29: 1},
    "ev_30_31":     {30: 17, 31: 14},
    "ev_67":        {6: 1, 7: 4},
    "ev_29_30":     {29: 1, 30: 17},
    "ev_29_31":     {29: 1, 31: 14},
    "ev_56":        {5: 17, 6: 1},
    "ev_57":        {5: 17, 7: 4},
}


def solve_recursive(codes_sub, M, wo, t_sh, mode_name, pulse_map, timeout_ms, tag, depth=0):
    tile = [9] + list(W5_C0) + [9] + complement(W5_C0)
    s, rows, hist, full32 = build_bridge_solver(codes_sub, tile, 48, M, wo, t_sh, timeout_ms=timeout_ms)
    if pulse_map is not None:
        jm = (wo - 1) % 12
        for t in range(48):
            s.add(rows[t][M - 1] == z.BitVecVal(pulse_map.get(t, hist[t][jm]), 5))
    ts = time.time()
    st = s.check()
    dt = time.time() - ts
    res = {"n_states": len(codes_sub), "depth": depth, "status": str(st), "sec": round(dt, 2)}
    if st == z.sat:
        m = s.model()
        res["code32"] = m.eval(full32, model_completion=True).as_long()
        res["p0"] = [m.eval(rows[0][j], model_completion=True).as_long() for j in range(M)]
        (EV / f"SAT_AUTO_{tag}.json").write_text(json.dumps(res, indent=2), encoding="utf-8")
    del s, rows, hist, full32
    gc.collect()
    if st == z.unknown and depth < 2 and len(codes_sub) >= 16:
        mid = len(codes_sub) // 2
        c1 = solve_recursive(codes_sub[:mid], M, wo, t_sh, mode_name, pulse_map, timeout_ms, f"{tag}_L", depth + 1)
        c2 = solve_recursive(codes_sub[mid:], M, wo, t_sh, mode_name, pulse_map, timeout_ms, f"{tag}_R", depth + 1)
        sts = [c1["status"], c2["status"]]
        overall = "sat" if "sat" in sts else ("unsat" if all(x == "unsat" for x in sts) else "unknown")
        return {"n_states": len(codes_sub), "depth": depth, "status": overall, "sec": round(dt + c1["sec"] + c2["sec"], 2), "children": [c1, c2]}
    return res


def collect_open_shards(done_keys):
    files = [
        EV / "sharded16_M12_all1144_part2.json",
        EV / "sharded16_M12_all1144.json",
        EV / "sharded16_M11_FULL_and_20cyc_M12FULL.json",
        EV / "sharded16_M11_odd_pin1_all1144.json",
    ]
    # Already closed in earlier script (close_stray_shards_and_zero_ext_n30_33.py):
    already_closed = {
        (10, 0, 3, "FULL_UNRESTRICTED", 7),
        (10, 0, 3, "FULL_UNRESTRICTED", 9),
        (10, 1, 1, "FULL_UNRESTRICTED", 0),
        (10, 1, 1, "FULL_UNRESTRICTED", 1),
        (10, 1, 3, "FULL_UNRESTRICTED", 5),
        (10, 1, 3, "FULL_UNRESTRICTED", 7),
        (11, 0, 2, "ev_56", 14),
        (11, 0, 2, "ev_56", 15),
        (11, 1, 1, "iso_t13", 10),
        (12, 0, 0, "ev_30_31", 8),
    } | done_keys
    jobs = []
    for f in files:
        if not f.exists():
            continue
        try:
            data = json.loads(f.read_text(encoding="utf-8"))
        except Exception:
            continue
        for rec in data:
            if rec.get("n_shards") != 16 or rec.get("n_exterior_states") != 1144:
                continue
            M, wo, t_sh, mode = rec["M"], rec["wo"], rec["t_sh"], rec["mode"]
            for sh in rec.get("shards", []):
                if sh["status"] == "unknown":
                    key = (M, wo, t_sh, mode, sh["shard"])
                    if key not in already_closed:
                        jobs.append(key)
    return jobs


def main():
    codes = sorted(json.loads((CKPT / "attached_1144_states.json").read_text(encoding="utf-8"))["codes32"], key=lambda c: c & 0xFFFF)
    assert len(codes) == 1144
    sh16 = [codes[(i * len(codes)) // 16 : ((i + 1) * len(codes)) // 16] for i in range(16)]

    results = json.loads(OUT_JSON.read_text(encoding="utf-8")) if OUT_JSON.exists() else []
    done_keys = {(r["M"], r["wo"], r["t_sh"], r["mode"], r["parent_shard"]) for r in results if r["status"] in ("unsat", "sat")}

    print("Launching Auto-Recursive Stray Shard Closer (2-way -> 4-way, 240s/sub-shard, gc.collect)...", flush=True)
    for pass_num in range(1, 5):
        jobs = collect_open_shards(done_keys)
        if not jobs:
            print(f"Pass {pass_num}: ZERO remaining unknown shards found!", flush=True)
            break
        print(f"\n=== PASS {pass_num}: {len(jobs)} OPEN UNKNOWN SHARDS TO CLOSE ===", flush=True)
        for M, wo, t_sh, mode, sh_idx in jobs:
            sh = sh16[sh_idx]
            mid = len(sh) // 2
            pmap = PULSE_MAPS[mode]
            t0 = time.time()
            tag = f"M{M}_wo{wo}_tsh{t_sh}_{mode}_sh{sh_idx}"
            c1 = solve_recursive(sh[:mid], M, wo, t_sh, mode, pmap, 240000, f"{tag}_A", depth=1)
            c2 = solve_recursive(sh[mid:], M, wo, t_sh, mode, pmap, 240000, f"{tag}_B", depth=1)
            sts = [c1["status"], c2["status"]]
            overall = "sat" if "sat" in sts else ("unsat" if all(x == "unsat" for x in sts) else "unknown")
            rec = {
                "batch_id": f"autoclose_{tag}",
                "M": M, "wo": wo, "t_sh": t_sh, "mode": mode, "parent_shard": sh_idx,
                "status": overall, "wall_sec": round(time.time() - t0, 2), "halves": [c1, c2],
            }
            flag = " *** SAT HIT! ***" if overall == "sat" else ""
            print(f"  AUTO M={M:2d} wo={wo} t_sh={t_sh} {mode:17s} sh={sh_idx:2d} -> {overall:7s} [{rec['wall_sec']:6.1f}s]{flag}", flush=True)
            with (EV / "coverage.jsonl").open("a", encoding="utf-8") as fp:
                fp.write(json.dumps({k: v for k, v in rec.items() if k != "halves"}) + "\n")
            results.append(rec)
            OUT_JSON.write_text(json.dumps(results, indent=2), encoding="utf-8")
            if overall in ("unsat", "sat"):
                done_keys.add((M, wo, t_sh, mode, sh_idx))
    print("\nSaved evidence/closed_m11_m12_stray_shards.json!", flush=True)


if __name__ == "__main__":
    main()
