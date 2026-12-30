"""25% Compute Allocation (§1, §2, §4): Heavy-Tail Randomized SAT Seed Portfolio for Unrestricted T^{24} at n = 30!
Empirical discovery:
  Identical unrestricted T^{24} formulas (diffing ONLY in let-var naming / CDCL variable ordering!)
  exhibit 8x heavy-tail runtime variance: e.g. n=29 (0,3) solves UNSAT in 39.91s on one ordering
  and >341s on another; n=30 (2,3) solves UNSAT in 56.35s!
Tests a randomized CDCL portfolio (sat.random_seed = 1..8, sat.phase = caching/random, 90s/seed)
on the open n=30 branches (t_sh=1, a_last=3), (t_sh=3, a_last=3), and (t_sh=0, a_last=7)!
"""
import concurrent.futures
import json
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT / ".tmp" / "lyc48solver"))
sys.path.insert(0, str(ROOT))

import z3 as z

RUN = Path(__file__).resolve().parent.parent
EV = RUN / "evidence"
CKPT = RUN / "checkpoints"


def run_seed(args):
    smt_path, seed, phase_mode, restart_mode, timeout_ms = args
    z.set_param("sat.random_seed", seed)
    z.set_param("sat.phase", phase_mode)
    s = z.SolverFor("QF_BV")
    s.set("timeout", timeout_ms)
    s.set("random_seed", seed)
    s.set("phase", phase_mode)
    s.set("restart", restart_mode)
    s.from_file(str(smt_path))
    t0 = time.time()
    st = s.check()
    dt = time.time() - t0
    rec = {
        "file": smt_path.name,
        "seed": seed,
        "phase": phase_mode,
        "restart": restart_mode,
        "status": str(st),
        "sec": round(dt, 2),
    }
    if st == z.sat:
        rec["model_alert"] = "SAT_FOUND_VERIFY_IMMEDIATELY"
    return rec


def main():
    targets = [
        CKPT / "T24_unrestricted_canon_n30_tsh1_alast3.smt2",
        CKPT / "T24_unrestricted_canon_n30_tsh0_alast7.smt2",
        CKPT / "T24_unrestricted_canon_n30_tsh2_alast7.smt2",
        CKPT / "T24_unrestricted_canon_n30_tsh3_alast7.smt2",
        CKPT / "T24_unrestricted_canon_n30_tsh1_alast7.smt2",
    ]
    results = []
    out_path = EV / "portfolio_unrestricted_n30_test.json"
    with concurrent.futures.ProcessPoolExecutor(max_workers=2) as ex:
        for p in targets:
            if not p.exists():
                print(f"Waiting/missing {p.name}", flush=True)
                continue
            print(f"\n=== PORTFOLIO on {p.name} (10 diverse seeds x 105s) ===", flush=True)
            configs = [
                (p, 1,  "caching",      "ema",       105000),
                (p, 2,  "caching",      "luby",      105000),
                (p, 3,  "random",       "ema",       105000),
                (p, 4,  "always_false", "luby",      105000),
                (p, 5,  "basic_caching","geometric", 105000),
                (p, 6,  "always_true",  "ema",       105000),
                (p, 7,  "caching",      "geometric", 105000),
                (p, 11, "random",       "luby",      105000),
                (p, 17, "caching",      "ema",       105000),
                (p, 23, "basic_caching","luby",      105000),
            ]
            solved = False
            for i in range(0, len(configs), 2):
                batch = configs[i:i+2]
                res = list(ex.map(run_seed, batch))
                for r in res:
                    results.append(r)
                    print(f"  {r['file']} seed={r['seed']:2d} phase={r['phase']:13s} rst={r['restart']:9s} -> {r['status']:7s} [{r['sec']:6.2f}s]", flush=True)
                    with (EV / "coverage.jsonl").open("a", encoding="utf-8") as fp:
                        fp.write(json.dumps({"batch_id": f"portfolio_{r['file']}_s{r['seed']}", "family": "w5_I0", **r}) + "\n")
                    out_path.write_text(json.dumps(results, indent=2), encoding="utf-8")
                    if r["status"] in ("unsat", "sat"):
                        solved = True
                if solved:
                    print(f"  *** PORTFOLIO SOLVED {p.name}! Stopping remaining seeds! ***", flush=True)
                    break
    out_path.write_text(json.dumps(results, indent=2), encoding="utf-8")
    print("\nSaved evidence/portfolio_unrestricted_n30_test.json!", flush=True)


if __name__ == "__main__":
    main()
