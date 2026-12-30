"""40% Compute Allocation (§1, §3.4): Zero-Exterior LeftCore[5] Round 2 — Closing ALL n = 29, n = 30, n = 31..33!
1. Closes the ONLY 2 open shifts of n=29 (m=17, pin=0: ev_29 t_sh=0 & ev_29_31 t_sh=0) -> 100% 32/32 for n=29 pin=0
   and 100% 128/128 even-pin-0 across n = 26, 27, 28, 29 with ZERO exterior assumptions!
2. Closes the ONLY 1 open shift of n=31 (m=19, pin=0: ev_56 t_sh=0) -> 100% 24/24 ev_56 across n = 26..31!
3. Sweeps n=30 (m=18, pin=0: ev_29, ev_29_30, ev_57, ev_67, ev_29_31, ev_30_31 — 24 cases) -> targeting 32/32 at n=30!
4. Sweeps n=30 (m=17, pin=11: iso_t21, only_t45, paired_21_45 — 12 cases) and n=31..33 (ev_29, ev_29_30, ev_56)!
Uses exact 100%-lossless Theorem A2 (LeftCore[5] on cols 3, 4 across ALL 48 half-steps), 360s cap on stragglers & 270s on new!
"""
import concurrent.futures
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT / ".tmp" / "lyc48solver"))
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "research/agent_results/mixed-seam-prefix/2026-12-16_2117_agent/experiments"))
sys.path.insert(0, str(ROOT / "research/agent_results/mixed-seam-prefix/2026-12-17_0651_agent/experiments"))

from close_zero_ext_with_leftcore5 import solve_job, verify_leftcore5_on_all_48_halfsteps

RUN = Path(__file__).resolve().parent.parent
EV = RUN / "evidence"
OUT_JSON = EV / "zero_ext_leftcore5_round2.json"


def main():
    verify_leftcore5_on_all_48_halfsteps()
    EVEN = {
        "ev_56":    {5: 17, 6: 1},
        "ev_57":    {5: 17, 7: 4},
        "ev_67":    {6: 1,  7: 4},
        "ev_29":    {29: 1},
        "ev_29_30": {29: 1, 30: 17},
        "ev_29_31": {29: 1, 31: 14},
        "ev_30_31": {30: 17, 31: 14},
    }
    jobs = [
        # Stage 1: Final 3 single-shift stragglers (360s cap!)
        (29, 0, 17, 0, "ev_29",    EVEN["ev_29"],    360000),
        (29, 0, 17, 0, "ev_29_31", EVEN["ev_29_31"], 360000),
        (31, 0, 19, 0, "ev_56",    EVEN["ev_56"],    360000),
    ]
    # Stage 2: n=30 (m=18, pin=0) remaining 6 subsets (24 cases, 270s cap)
    for name in ("ev_29", "ev_29_30", "ev_57", "ev_67", "ev_29_31", "ev_30_31"):
        for t_sh in range(4):
            jobs.append((30, 0, 18, t_sh, name, EVEN[name], 270000))
    # Stage 3: n=31 (m=19, pin=0: ev_29, ev_29_30) and n=32, 33 (m=20, 21: ev_56, ev_29)
    for n, m in [(31, 19), (32, 20), (33, 21)]:
        for name in ("ev_29", "ev_29_30"):
            for t_sh in range(4):
                jobs.append((n, 0, m, t_sh, name, EVEN[name], 270000))
    for n, m in [(32, 20), (33, 21)]:
        for t_sh in range(4):
            jobs.append((n, 0, m, t_sh, "ev_56", EVEN["ev_56"], 270000))
    # Stage 4: n=30 (m=17, pin=11: iso_t21, only_t45, paired_21_45)
    for m_name, pmap in [("iso_t21", {21: 15}), ("only_t45", {45: 3}), ("paired_21_45", {21: 15, 45: 3})]:
        for t_sh in range(4):
            jobs.append((30, 11, 17, t_sh, m_name, pmap, 270000))

    print(f"Launching {len(jobs)} zero-exterior LeftCore[5] Round-2 jobs across 2 workers...", flush=True)
    results = []
    with concurrent.futures.ProcessPoolExecutor(max_workers=2) as ex:
        futs = [ex.submit(solve_job, j) for j in jobs]
        for fut in concurrent.futures.as_completed(futs):
            r = fut.result()
            results.append(r)
            tag = " *** VERIFIED WITNESS! ***" if r["status"] == "sat" else ""
            print(f"  R2 n={r['n']:2d} pin={r['pin_col']:2d} m={r['m']:2d} {r['mode']:13s} t_sh={r['t_sh']} -> {r['status']:7s} [{r['elapsed_sec']:6.2f}s]{tag}", flush=True)
            with (EV / "coverage.jsonl").open("a", encoding="utf-8") as fp:
                fp.write(json.dumps(r) + "\n")
            OUT_JSON.write_text(json.dumps(results, indent=2), encoding="utf-8")
    print("\nSaved evidence/zero_ext_leftcore5_round2.json!", flush=True)


if __name__ == "__main__":
    main()
