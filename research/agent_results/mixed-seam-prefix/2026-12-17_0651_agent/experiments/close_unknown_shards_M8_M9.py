"""Sub-shard Closer for Any Remaining Unknown Shards in evidence/sharded_bridges_M8_11.json!
Splits each unknown 143-state shard into 4 disjoint sub-shards of ~36 states (exact union = 143 states!)
with 180s timeout per sub-shard, closing M=8 wo=0 t_sh=2 shard 4 (completing ALL 72/72 M=0..8 UNSAT!)
and any single-shard unknowns at M=9, 10, 11!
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
SRC_JSON = EV / "sharded_bridges_M8_11.json"

PULSE_MAPS = {
    "unrestricted": None,
    "iso_t13": {13: 15},
    "paired_13_37": {13: 15, 37: 3},
    "only_t37": {37: 3},
    "neither": {},
    "ev_5": {5: 17},
    "ev_56": {5: 17, 6: 1},
    "ev_57": {5: 17, 7: 4},
    "ev_67": {6: 1, 7: 4},
    "ev_29": {29: 1},
    "ev_29_30": {29: 1, 30: 17},
    "ev_29_31": {29: 1, 31: 14},
    "ev_30_31": {30: 17, 31: 14},
}


def solve_subshard(args):
    sub_codes, M, wo, t_sh, mode_name, parent_sh, sub_i, n_sub, timeout_ms = args
    tile = [9] + list(W5_C0) + [9] + complement(W5_C0)
    s, rows, hist, full32 = build_bridge_solver(sub_codes, tile, 48, M, wo, t_sh, timeout_ms=timeout_ms)
    pmap = PULSE_MAPS[mode_name]
    if pmap is not None:
        jm = (wo - 1) % 12
        for t in range(48):
            s.add(rows[t][M - 1] == z.BitVecVal(pmap.get(t, hist[t][jm]), 5))
    t0 = time.time()
    st = s.check()
    dt = time.time() - t0
    rec = {
        "M": M, "wo": wo, "t_sh": t_sh, "mode": mode_name,
        "parent_shard": parent_sh, "sub_shard": sub_i, "n_sub": n_sub, "n_states": len(sub_codes),
        "status": str(st), "sec": round(dt, 2),
    }
    if st == z.sat:
        m = s.model()
        rec["code32"] = m.eval(full32, model_completion=True).as_long()
        rec["p0"] = [m.eval(rows[0][j], model_completion=True).as_long() for j in range(M)]
        (EV / f"SAT_SUBSHARD_M{M}_wo{wo}_tsh{t_sh}_{mode_name}_sh{parent_sh}_{sub_i}.json").write_text(
            json.dumps(rec, indent=2), encoding="utf-8"
        )
    return rec


def main():
    codes = sorted(json.loads(CACHE_PATH.read_text(encoding="utf-8"))["codes32"], key=lambda c: c & 0xFFFF)
    n_shards = 8
    shards = [codes[(i * len(codes)) // n_shards : ((i + 1) * len(codes)) // n_shards] for i in range(n_shards)]
    data = json.loads(SRC_JSON.read_text(encoding="utf-8"))

    # Collect all unknown cases with <= 2 unknown shards (prioritizing M=8 first, then M=9 non-subsumed!)
    targets = []
    for r in data:
        if r["status"] != "unsat" and r["mode"] != "neither":
            unks = [sh["shard"] for sh in r["shards"] if sh["status"] != "unsat"]
            if 1 <= len(unks) <= 2:
                targets.append((r["M"], r["wo"], r["t_sh"], r["mode"], unks))
    targets.sort()
    print(f"Found {len(targets)} near-closed cases to finish via 4-way sub-sharding (~36 states/sub):", flush=True)
    for t in targets:
        print(" ", t, flush=True)

    n_sub = 4
    out = []
    with concurrent.futures.ProcessPoolExecutor(max_workers=4) as ex:
        for M, wo, t_sh, mode_name, unks in targets:
            all_sub_res = []
            for parent_sh in unks:
                sh_codes = shards[parent_sh]
                subs = [sh_codes[(j * len(sh_codes)) // n_sub : ((j + 1) * len(sh_codes)) // n_sub] for j in range(n_sub)]
                tasks = [(subs[j], M, wo, t_sh, mode_name, parent_sh, j, n_sub, 180000) for j in range(n_sub)]
                res = list(ex.map(solve_subshard, tasks))
                all_sub_res.extend(res)
            statuses = [x["status"] for x in all_sub_res]
            overall = "sat" if "sat" in statuses else ("unsat" if all(x == "unsat" for x in statuses) else "unknown")
            rec = {
                "batch_id": f"bridge1144_subsharded_close_M{M}_wo{wo}_tsh{t_sh}_{mode_name}",
                "family": "w5_I0", "M": M, "wo": wo, "t_sh": t_sh, "mode": mode_name,
                "closed_parent_shards": unks, "status": overall,
                "sub_unsat": statuses.count("unsat"), "sub_total": len(statuses),
                "sub_results": all_sub_res,
            }
            print(f"  => CLOSE M={M:2d} wo={wo} t_sh={t_sh} {mode_name:13s} (parent_shards={unks}): {overall.upper()} ({rec['sub_unsat']}/{rec['sub_total']})", flush=True)
            out.append(rec)
            with (EV / "coverage.jsonl").open("a", encoding="utf-8") as fp:
                fp.write(json.dumps({k: v for k, v in rec.items() if k != "sub_results"}) + "\n")
    (EV / "closed_unknown_shards_M8_M9.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
    print("\nSaved evidence/closed_unknown_shards_M8_M9.json!", flush=True)


if __name__ == "__main__":
    main()
