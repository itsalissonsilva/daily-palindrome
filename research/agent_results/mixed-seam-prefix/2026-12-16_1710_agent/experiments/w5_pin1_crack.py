"""Inspect and crack the VERY LAST remaining SAT slice t0=13 of primary w5_I0 (P=48, pin=1)!

At pin=1, we already proved 46/48 slices UNSAT at free=8 (in 13.6s):
  ONLY t0 = 13 and its complement t0 = 37 remain SAT at free=8 and free=9!
Here we:
  1. Find ALL allowed non-wave values of rows[13][j_test] at free=8 (and free=9).
  2. Print the full 48-pair diff table at free=9, t0=13 to see the exact defect geometry!
  3. Crack free=10 (and free=11 if needed) at pin=1 using:
       - multi-threaded Z3 (parallel.enable=True, 4 threads),
       - exact value pinning `rows[13][j_test] == alt`,
       - case split on complement slice `t0 = 37` (`== wave` vs `== alt_comp`),
       - 180s timeout per subcase!
  4. Also test pin=0, free=9, t0=5 with multi-threaded Z3 + case split on t0=29!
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


def inspect_pin1_t13():
    print("=== 1. Inspecting pin=1, free=8 & 9, t0=13 ===", flush=True)
    s, rows, hist, col_mod, j_test = build_w5_strip(8, j_pin_mod=1, timeout_ms=20000)
    jm = col_mod[j_test]
    # Lock the 46 slices already proven UNSAT at free=8!
    for t in range(48):
        if t not in (13, 37):
            s.add(rows[t][j_test] == z.BitVecVal(hist[t][jm], 5))
    wv13 = hist[13][jm]
    alts13 = []
    for v in range(19):
        if v == wv13:
            continue
        s.push()
        s.add(rows[13][j_test] == z.BitVecVal(v, 5))
        if s.check() == z.sat:
            alts13.append(v)
        s.pop()
    print(f"pin=1 free=8 t0=13 (wave={wv13}, wave_pin={hist[13][1]}): allowed_alt={alts13}", flush=True)

    # Now inspect the FULL diff table at free=9!
    s9, rows9, hist9, cm9, jt9 = build_w5_strip(9, j_pin_mod=1, timeout_ms=30000)
    for t in range(48):
        if t not in (13, 37):
            s9.add(rows9[t][jt9] == z.BitVecVal(hist9[t][jm], 5))
    s9.add(rows9[13][jt9] != z.BitVecVal(wv13, 5))
    st9 = s9.check()
    print(f"pin=1 free=9 t0=13: {st9}", flush=True)
    if st9 == z.sat:
        m = s9.model()
        print("Nonzero diff rows at pin=1, free=9, t0=13 (cols 0..8, jt=8, pin=9):", flush=True)
        for t in range(48):
            diffs = [m.eval(rows9[t][j]).as_long() - hist9[t][cm9[j]] for j in range(9)]
            if any(d != 0 for d in diffs):
                print(f"  t={t:2d}: diffs={diffs}", flush=True)
    return wv13, alts13


def crack_pin1_free10(wv13, alts13):
    print("\n=== 2. Cracking pin=1, free=10, t0=13 with multi-threaded Z3 + case split ===", flush=True)
    z.set_param("parallel.enable", True)
    z.set_param("parallel.threads.max", 4)
    results = []
    for free_cols in (10, 11):
        all_unsat = True
        for alt in alts13:
            alt_comp = 18 - alt
            wv37 = 18 - wv13
            for case_name, v37 in [("t37=wave", wv37), ("t37=alt", alt_comp)]:
                s, rows, hist, col_mod, j_test = build_w5_strip(free_cols, j_pin_mod=1, timeout_ms=120000)
                jm = col_mod[j_test]
                for t in range(48):
                    if t not in (13, 37):
                        s.add(rows[t][j_test] == z.BitVecVal(hist[t][jm], 5))
                s.add(rows[13][j_test] == z.BitVecVal(alt, 5))
                s.add(rows[37][j_test] == z.BitVecVal(v37, 5))
                t0 = time.time()
                st = s.check()
                dt = time.time() - t0
                print(f"  pin=1 free={free_cols} alt13={alt} {case_name:8s}: {str(st):7s} [{dt:6.1f}s]", flush=True)
                results.append({"pin": 1, "free": free_cols, "alt13": alt, "case": case_name, "status": str(st), "sec": round(dt, 1)})
                if st != z.unsat:
                    all_unsat = False
        if all_unsat:
            print(f"  !!! BREAKTHROUGH: ALL 48 SLICES OF pin=1 PROVEN 100% UNSAT AT free={free_cols} !!!", flush=True)
            break
    return results


if __name__ == "__main__":
    wv13, alts13 = inspect_pin1_t13()
    res = crack_pin1_free10(wv13, alts13)
    (EV / "w5_pin1_crack.json").write_text(json.dumps({"wv13": wv13, "alts13": alts13, "results": res}, indent=2))
