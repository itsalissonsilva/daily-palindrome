"""40% Compute Allocation (§1, §3.4): ZERO-EXTERIOR-ASSUMPTION Even Pin 0 Across ALL Remaining Lengths n = 29..33 (m = 17..21)!
Recall:
  - n = 26 (m=14), n = 27 (m=15), n = 28 (m=16) ALL 96/96 even-pin-0 cases ({5},{5,6},{5,7},{6,7} + +24 translates x 4 shifts)
    are ALREADY 100% PROVED UNSAT with ZERO exterior assumptions (ev_5 and ev_56 took only 25-31s even at n=28, m=16!!)!
  - Now sweep n = 29, 30, 31, 32, 33 (m = 17, 18, 19, 20, 21) across {5}, {5,6}, {5,7}, {6,7} and +24 translates
    using ONLY exact A_0 = 17 + certified checkpoints/left3_4cycle_P48_cert.smt2!
  - If ANY SAT hit occurs, IMMEDIATELY reconstructs full length-n prefix and runs research.check_seam_witness!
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

from primary_T24_leftstrip_n26_33 import solve_leftstrip_job

RUN = Path(__file__).resolve().parent.parent
EV = RUN / "evidence"


def main():
    n_workers = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    modes = [
        ("ev_5", {5: 17}),
        ("ev_56", {5: 17, 6: 1}),
        ("ev_29", {29: 1}),
        ("ev_29_30", {29: 1, 30: 17}),
        ("ev_57", {5: 17, 7: 4}),
        ("ev_67", {6: 1, 7: 4}),
        ("ev_29_31", {29: 1, 31: 14}),
        ("ev_30_31", {30: 17, 31: 14}),
    ]
    # Order fastest modes (ev_5, ev_56, ev_29, ev_29_30) across ALL n = 29..33 FIRST, then ev_57, ev_67, ev_29_31, ev_30_31!
    jobs = []
    for m_name, pmap in modes:
        for n in range(29, 34):
            m = n - 12  # pin_col = 0 -> m = 17..21
            for t_sh in range(4):
                jobs.append((n, 0, m, t_sh, m_name, pmap, 120000, t_sh == 0 and m_name in ("ev_5", "ev_56")))

    print(f"Launching {len(jobs)} ZERO-EXTERIOR even-pin-0 jobs (n=29..33, m=17..21) across {n_workers} workers (120s budget)...", flush=True)
    out_path = EV / "zero_ext_even_pin0_n29_33.json"
    results = []
    with concurrent.futures.ProcessPoolExecutor(max_workers=n_workers) as ex:
        futs = [ex.submit(solve_leftstrip_job, j) for j in jobs]
        for fut in concurrent.futures.as_completed(futs):
            rec = fut.result()
            results.append(rec)
            tag = " *** VERIFIED WITNESS! ***" if rec["status"] == "sat" else ""
            print(f"  n={rec['n']:2d} m={rec['m']:2d} pin= 0 t_sh={rec['t_sh']} {rec['mode']:10s} -> {rec['status']:7s} [{rec['elapsed_sec']:6.2f}s]{tag}", flush=True)
            with (EV / "coverage.jsonl").open("a", encoding="utf-8") as fp:
                fp.write(json.dumps(rec) + "\n")
            if rec["status"] == "sat":
                print("  CERTIFICATION:", rec.get("certification"), flush=True)
            out_path.write_text(json.dumps(results, indent=2), encoding="utf-8")

    results.sort(key=lambda r: (r["mode"], r["n"], r["t_sh"]))
    out_path.write_text(json.dumps(results, indent=2), encoding="utf-8")
    print("\nSaved evidence/zero_ext_even_pin0_n29_33.json!", flush=True)


if __name__ == "__main__":
    main()
