"""PRIORITY 1 & 2 DEEPENING:
  1. Push ALL 1,144 physically-attached GSGSGSGS exterior states -> PRIMARY w5_I0 (P = 48)
     with exact 4-bit wave pin to bridge widths M = 5, 6, 7! (Zero prelocks, retaining all
     unknowns; exports exact SMT-LIB2 solver input for M = 4 into checkpoints/!)
  2. Exact Backward Causal Cone of the Single Odd-Pin Pulse (pin = 1, t = 13 ONLY, t = 37 == wave,
     exact 4-bit pin, free = 8):
     For EVERY time slice t in 0..47 at depth d = 2 (col m-2) and depth d = 3 (col m-3),
     determine exact UNSAT vs SAT vs UNKNOWN, mapping the exact interface traces that can
     survive backward propagation from the single pulse at t = 13!
"""
import json
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT / ".tmp" / "lyc48solver"))
sys.path.insert(0, str(ROOT))

import z3 as z
from audit_gaps_and_pin0_4bit import build_w5_exact_4bit_strip
from priority2_1104_intersect import extract_all_1144_attached_states, intersect_1144_with_wave
from research.mixed_seam import C0 as W5_C0
from research.self_similar_interior import complement

RUN = Path(__file__).resolve().parent.parent
EV = RUN / "evidence"
CKPT = RUN / "checkpoints"


def map_single_pulse_causal_cone():
    print("\n=== PART 2: Exact Backward Causal Cone of Single Odd-Pin Pulse (pin=1, t=13 ONLY, free=8) ===", flush=True)
    # Build exact 4-bit strip at pin=1, free=8, locking col m-1 (j=7) to wave EXCEPT t=13 -> 15!
    # (Remember check_agent_gaps --pin certified zero-prelock that NO other deviation at col m-1 exists!)
    s, rows, hist, cm, jt = build_w5_exact_4bit_strip(8, 1, timeout_ms=15000)
    jm = cm[jt]
    for t in range(48):
        if t == 13:
            s.add(rows[t][jt] == z.BitVecVal(15, 5))
        else:
            s.add(rows[t][jt] == z.BitVecVal(hist[t][jm], 5))
    assert s.check() == z.sat, "Single pulse positive control failed!"

    cone = {}
    for depth in (2, 3):
        j_col = 8 - depth  # depth 2 -> col 6 (m-2), depth 3 -> col 5 (m-3)
        col_m = cm[j_col]
        sat_t, unsat_t, unk_t = [], [], []
        t0 = time.time()
        for t in range(48):
            s.push()
            s.add(rows[t][j_col] != z.BitVecVal(hist[t][col_m], 5))
            st = s.check()
            s.pop()
            if st == z.sat:
                sat_t.append(t)
            elif st == z.unsat:
                unsat_t.append(t)
            else:
                unk_t.append(t)
        dt = time.time() - t0
        print(f"  depth d={depth} (col m-{depth}): SAT={len(sat_t)}/48 {sat_t} | UNSAT={len(unsat_t)}/48 | UNK={len(unk_t)} [{dt:.1f}s]", flush=True)
        cone[f"depth_{depth}"] = {"sat": sat_t, "unsat": unsat_t, "unk": unk_t, "sec": round(dt, 1)}
    return cone


def main():
    print("=== PART 1: ALL 1,144 Attached Exterior States -> PRIMARY w5_I0 (M = 5, 6, 7) ===", flush=True)
    states_list, _ = extract_all_1144_attached_states()
    I0_w5 = [9] + list(W5_C0) + [9] + complement(W5_C0)
    r_deep = intersect_1144_with_wave(states_list, "PRIMARY_w5_I0", I0_w5, 48, M_list=(5, 6, 7), timeout_ms=45000)

    r_cone = map_single_pulse_causal_cone()
    (EV / "priority2_deep_w5_and_cone.json").write_text(json.dumps({
        "primary_w5_1144_M5_7": r_deep,
        "single_pulse_causal_cone": r_cone,
    }, indent=2))
    print("\nDONE! Saved evidence/priority2_deep_w5_and_cone.json", flush=True)


if __name__ == "__main__":
    main()
