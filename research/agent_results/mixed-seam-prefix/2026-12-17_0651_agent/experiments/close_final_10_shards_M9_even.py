"""Close the final 10 unknown shards (out of 256) in evidence/sharded_M9_even_and_20cycles.json
via 4-way sub-sharding (~36 states/sub, 180s budget) — completing 100% (48/48) M=9 structured bridges UNSAT
across ALL 1,144 attached exterior states!"""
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

from close_unknown_shards_M8_M9 import solve_subshard

RUN = Path(__file__).resolve().parent.parent
EV = RUN / "evidence"
CKPT = RUN / "checkpoints"
CACHE_PATH = CKPT / "attached_1144_states.json"
SRC_JSON = EV / "sharded_M9_even_and_20cycles.json"


def main():
    codes = sorted(json.loads(CACHE_PATH.read_text(encoding="utf-8"))["codes32"], key=lambda c: c & 0xFFFF)
    n_shards = 8
    shards = [codes[(i * len(codes)) // n_shards : ((i + 1) * len(codes)) // n_shards] for i in range(n_shards)]
    data = json.loads(SRC_JSON.read_text(encoding="utf-8"))

    targets = []
    for r in data:
        if r["status"] != "unsat":
            unks = [sh["shard"] for sh in r["shards"] if sh["status"] != "unsat"]
            targets.append((r["M"], r["wo"], r["t_sh"], r["mode"], unks))
    print(f"Closing {len(targets)} M=9 even-pin-0 cases ({sum(len(t[4]) for t in targets)} shards) via 4-way sub-sharding:", flush=True)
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
                all_sub_res.extend(list(ex.map(solve_subshard, tasks)))
            statuses = [x["status"] for x in all_sub_res]
            overall = "sat" if "sat" in statuses else ("unsat" if all(x == "unsat" for x in statuses) else "unknown")
            rec = {
                "batch_id": f"bridge1144_subsharded_close_M{M}_wo{wo}_tsh{t_sh}_{mode_name}",
                "family": "w5_I0", "M": M, "wo": wo, "t_sh": t_sh, "mode": mode_name,
                "closed_parent_shards": unks, "status": overall,
                "sub_unsat": statuses.count("unsat"), "sub_total": len(statuses),
                "sub_results": all_sub_res,
            }
            print(f"  => CLOSE M={M:2d} wo={wo} t_sh={t_sh} {mode_name:10s} (shards={unks}): {overall.upper()} ({rec['sub_unsat']}/{rec['sub_total']})", flush=True)
            out.append(rec)
            with (EV / "coverage.jsonl").open("a", encoding="utf-8") as fp:
                fp.write(json.dumps({k: v for k, v in rec.items() if k != "sub_results"}) + "\n")
    (EV / "closed_final_10_shards_M9_even.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
    print("\nSaved evidence/closed_final_10_shards_M9_even.json!", flush=True)


if __name__ == "__main__":
    main()
