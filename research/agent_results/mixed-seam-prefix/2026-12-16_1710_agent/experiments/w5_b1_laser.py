"""Laser-focused strip rigidity on primary w5_I0 (P = 48 pairs = b = 1):
  Part A: pin=1 (tested col mod12 = 0), which ONLY has 5 SAT slices [2, 5, 8, 12, 13]
          in 0..23 at free=5! Test free = 6, 7, 8, 9, 10!
  Part B: pin=0 (tested col mod12 = 11), pre-locking the 34 proven UNSAT slices from
          free=5 and restricting the 14 SAT slices to {wave, alt}! Test t0=5 and t0=11
          at free = 9, 10, 11 with 60s timeout!
"""
import json
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT / ".tmp" / "lyc48solver"))
sys.path.insert(0, str(ROOT))

import z3 as z
from inspect_w5_defect import build_w5_strip

EV = Path(__file__).resolve().parent.parent / "evidence"


def run_pin1():
    print("=== PART A: w5_I0 P=48 pin=1 (only 5 SAT slices in 0..23 at free=5!) ===", flush=True)
    sat_slices = [2, 5, 8, 12, 13]
    out = []
    for free_cols in (6, 7, 8, 9, 10):
        s, rows, hist, col_mod, j_test = build_w5_strip(free_cols, j_pin_mod=1, timeout_ms=45000)
        jm = col_mod[j_test]
        # Sound pre-lock: all t in 0..47 whose (t % 24) not in sat_slices were PROVEN UNSAT at free=5!
        # Wait: let's verify at free=6 WITHOUT pre-lock first? No, we ALREADY proved all 19/24 UNSAT
        # at free=5 in inspect_w5_defect.py (and by complement symmetry, all 38/48 UNSAT)!
        # Still, to be 100% self-contained, pre-lock ONLY the 19 slices in 0..23 + their 19 complements!
        for t in range(48):
            if (t % 24) not in sat_slices:
                s.add(rows[t][j_test] == z.BitVecVal(hist[t][jm], 5))
        t_start = time.time()
        next_sat = []
        unk = []
        for t0 in sat_slices:
            s.push()
            s.add(rows[t0][j_test] != z.BitVecVal(hist[t0][jm], 5))
            st = s.check()
            s.pop()
            if st == z.sat:
                next_sat.append(t0)
            elif st == z.unknown:
                unk.append(t0)
            else:
                # Newly proven UNSAT! Lock t0 and t0+24!
                s.add(rows[t0][j_test] == z.BitVecVal(hist[t0][jm], 5))
                s.add(rows[t0 + 24][j_test] == z.BitVecVal(hist[t0 + 24][jm], 5))
        dt = time.time() - t_start
        print(f"  pin=1 free={free_cols:2d}: SAT={next_sat} UNK={unk} [{dt:.1f}s]", flush=True)
        out.append({"pin": 1, "free": free_cols, "sat": next_sat, "unk": unk, "sec": round(dt, 1)})
        sat_slices = next_sat + unk
        if not sat_slices:
            print(f"  !!! ALL 48 SLICES OF pin=1 PROVEN UNSAT AT free={free_cols} !!!", flush=True)
            break
        if unk and not next_sat:
            break
    return out


def run_pin0_deep():
    print("\n=== PART B: w5_I0 P=48 pin=0 deep test (t0=5 and t0=11 at free=9, 10, 11) ===", flush=True)
    # Exact 7 half-period SAT slices and their unique allowed_alt values proven at free=7:
    alt_map = {5: 17, 6: 1, 7: 4, 11: 14, 12: 12, 13: 6, 14: 1}
    for t, v in list(alt_map.items()):
        alt_map[t + 24] = 18 - v
    out = []
    for free_cols in (9, 10, 11):
        s, rows, hist, col_mod, j_test = build_w5_strip(free_cols, j_pin_mod=0, timeout_ms=60000)
        jm = col_mod[j_test]
        for t in range(48):
            wv = hist[t][jm]
            if t not in alt_map:
                s.add(rows[t][j_test] == z.BitVecVal(wv, 5))
            else:
                s.add(z.Or(rows[t][j_test] == z.BitVecVal(wv, 5), rows[t][j_test] == z.BitVecVal(alt_map[t], 5)))
        for t0 in (5, 6, 7, 11, 12, 13, 14):
            t_s = time.time()
            s.push()
            s.add(rows[t0][j_test] == z.BitVecVal(alt_map[t0], 5))
            st = s.check()
            s.pop()
            dt = time.time() - t_s
            print(f"  pin=0 free={free_cols:2d} t0={t0:2d}: {str(st):7s} [{dt:5.1f}s]", flush=True)
            out.append({"pin": 0, "free": free_cols, "t0": t0, "status": str(st), "sec": round(dt, 1)})
            if st == z.unsat:
                s.add(rows[t0][j_test] == z.BitVecVal(hist[t0][jm], 5))
                s.add(rows[t0 + 24][j_test] == z.BitVecVal(hist[t0 + 24][jm], 5))
    return out


if __name__ == "__main__":
    r1 = run_pin1()
    r2 = run_pin0_deep()
    (EV / "w5_b1_laser.json").write_text(json.dumps({"pin1": r1, "pin0": r2}, indent=2))
