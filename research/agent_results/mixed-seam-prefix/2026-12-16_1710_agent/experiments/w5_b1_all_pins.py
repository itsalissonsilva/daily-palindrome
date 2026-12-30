"""Scan ALL spatial phases j_pin = 2, 3, 4, 5 of PRIMARY w5_I0 (P = 48 pairs = b = 1)
(together with j_pin = 0, 1 already scanned, this covers ALL 12 spatial columns by
complement symmetry!) at free = 5, 6, 7, 8, with sound progressive locking of proven
UNSAT slices!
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


def scan_pin(j_pin, max_free=8):
    print(f"\n=== PRIMARY w5_I0 P=48 pin={j_pin} (testing col {(j_pin-1)%12} mod 12) ===", flush=True)
    sat_slices = list(range(24))
    out = []
    for free_cols in range(5, max_free + 1):
        timeout_ms = 12000 if free_cols <= 6 else 25000
        s, rows, hist, col_mod, j_test = build_w5_strip(free_cols, j_pin_mod=j_pin, timeout_ms=timeout_ms)
        jm = col_mod[j_test]
        # Sound pre-lock of slices already proven UNSAT at smaller free_cols!
        for t in range(48):
            if (t % 24) not in sat_slices:
                s.add(rows[t][j_test] == z.BitVecVal(hist[t][jm], 5))
        t0_all = time.time()
        next_sat, unk = [], []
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
                s.add(rows[t0][j_test] == z.BitVecVal(hist[t0][jm], 5))
                s.add(rows[t0 + 24][j_test] == z.BitVecVal(hist[t0 + 24][jm], 5))
        dt = time.time() - t0_all
        print(f"  pin={j_pin} free={free_cols}: SAT={len(next_sat)}/24 {next_sat} UNK={unk} [{dt:.1f}s]", flush=True)
        out.append({"pin": j_pin, "free": free_cols, "sat": next_sat, "unk": unk, "sec": round(dt, 1)})
        sat_slices = next_sat + unk
        if not sat_slices:
            print(f"  !!! BREAKTHROUGH: ALL 48 SLICES OF w5_I0 pin={j_pin} PROVEN UNSAT AT free={free_cols} !!!", flush=True)
            break
        if unk and not next_sat:
            break
    return out


def main():
    all_res = {}
    for j_pin in (2, 3, 4, 5):
        all_res[j_pin] = scan_pin(j_pin, max_free=8)
    (EV / "w5_b1_all_pins.json").write_text(json.dumps(all_res, indent=2))
    print("\nDONE! Saved evidence/w5_b1_all_pins.json", flush=True)


if __name__ == "__main__":
    main()
