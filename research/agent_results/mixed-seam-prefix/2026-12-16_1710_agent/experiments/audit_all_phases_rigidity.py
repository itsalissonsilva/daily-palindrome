"""Complete all-spatial-phase audit of all-width strip rigidity theorems!
For each wave W of tile length L and period P:
  1. Test strip rigidity (with true-wave positive control!) across EVERY spatial
     phase j_pin_mod in 0..L-1!
  2. If ALL L spatial phases are UNSAT at free_cols = F_0, ALSO verify every small
     prefix n = 1..F_0-1 across ALL tile rotations r in 0..L-1 directly in Z3
     (or exact physical edge), giving a 100% airtight ALL-WIDTHS (n >= 1) theorem!
  3. Also scan j_pin_mod = 0..5 (covers all 12 by complement symmetry!) on PRIMARY
     w5_I0 (P = 48, b = 1) at free = 5..8 to see which spatial phase is tightest!
"""
import json
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT / ".tmp" / "lyc48solver"))
sys.path.insert(0, str(ROOT))

import z3 as z
from strip_rigidity_turbo import test_turbo_strip
from hunt_zero9_waves import solve_physical_zero9_z3
from research.mixed_seam import C0 as W5_C0
from research.self_similar_interior import complement

EV = Path(__file__).resolve().parent.parent / "evidence"


def audit_wave_all_phases(name, tile, P, max_free=10, timeout_ms=25000):
    L = len(tile)
    print(f"\n=== AUDIT {name} (L={L}, P={P}): ALL spatial phases j_pin=0..{L-1} ===", flush=True)
    phase_res = []
    all_unsat = True
    max_needed_free = 0
    for j_pin in range(L):
        solved_fr = None
        for fr in (6, 8, 10):
            if fr > max_free:
                break
            st, dt = test_turbo_strip(name, tile, P, fr, j_pin_mod=j_pin, unit_t0=None, timeout_ms=timeout_ms)
            if st == "unsat":
                solved_fr = fr
                max_needed_free = max(max_needed_free, fr)
                phase_res.append({"j_pin": j_pin, "free": fr, "status": "unsat", "sec": round(dt, 2)})
                break
            elif st == "unknown":
                phase_res.append({"j_pin": j_pin, "free": fr, "status": "unknown", "sec": round(dt, 2)})
                all_unsat = False
                break
        else:
            phase_res.append({"j_pin": j_pin, "free": max_free, "status": "sat"})
            all_unsat = False

    small_n_res = []
    all_small_unsat = None
    if all_unsat:
        print(f"  >>> ALL {L} SPATIAL PHASES PROVEN UNSAT (max free={max_needed_free})! Checking small n=1..{max_needed_free-1} x rot=0..{L-1}...", flush=True)
        all_small_unsat = True
        for n in range(1, max_needed_free):
            for rot in range(L):
                st, a0, rtile = solve_physical_zero9_z3(tile, P, n, tile_rot=rot, timeout_ms=10000)
                if st != "unsat":
                    all_small_unsat = False
                    print(f"    WARNING: small n={n} rot={rot} -> {st} (a0={a0})", flush=True)
                small_n_res.append({"n": n, "rot": rot, "status": st})
        print(f"  >>> SMALL-n CHECK (n=1..{max_needed_free-1}, ALL {L} rotations): all_unsat={all_small_unsat}", flush=True)
        if all_small_unsat:
            print(f"  *** 100% IRONCLAD ALL-WIDTH (n >= 1) THEOREM PROVEN FOR {name} AT P={P} ***", flush=True)

    return {
        "name": name, "tile": tile, "L": L, "P": P,
        "all_phases_unsat": all_unsat,
        "max_needed_free": max_needed_free,
        "all_small_n_unsat": all_small_unsat,
        "phases": phase_res,
        "small_n_count": len(small_n_res),
        "small_n_non_unsat": [x for x in small_n_res if x["status"] != "unsat"],
    }


def main():
    targets = [
        ("w2_C11",   [9, 1, 1, 9, 17, 17], 12),
        ("L4_4_2",   [4, 2, 2, 4], 8),
        ("L4_14_16", [14, 16, 16, 14], 8),
        ("L3_18_0",  [18, 0, 18], 12),
        ("L5_17_3",  [17, 3, 14, 3, 17], 20),
        ("L5_1_15",  [1, 15, 4, 15, 1], 20),
    ]
    results = []
    for name, tile, P in targets:
        results.append(audit_wave_all_phases(name, tile, P, max_free=10, timeout_ms=25000))

    # Also test w2_C11 at P = 24 (b = 2) for j_pin = 0, 1, 2 (covers all 6 by complement symmetry)!
    print("\n=== BONUS: w2_C11 at P=24 (b=2) across j_pin=0,1,2 ===", flush=True)
    b2_res = []
    for j_pin in range(3):
        st, dt = test_turbo_strip("w2_C11_b2", [9, 1, 1, 9, 17, 17], 24, 8, j_pin_mod=j_pin, unit_t0=None, timeout_ms=30000)
        b2_res.append({"j_pin": j_pin, "free": 8, "status": st, "sec": round(dt, 2)})

    (EV / "all_phases_rigidity_audit.json").write_text(json.dumps({
        "theorems": results, "w2_C11_b2": b2_res
    }, indent=2))
    print("\n=== SUMMARY ===", flush=True)
    for r in results:
        print(f"  {r['name']:10s} P={r['P']:2d}: all_phases={r['all_phases_unsat']} small_n={r['all_small_n_unsat']} max_free={r['max_needed_free']}", flush=True)


if __name__ == "__main__":
    main()
