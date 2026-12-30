"""Fast Z3 QF_BV sweep of the 3 non-rigid w=2 short-clock waves at F=6 frames (12 pairs!)
across n = 2..20 (checking ALL 4 front phases, quick timeout per width!).
"""
import json
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT / ".tmp" / "lyc48solver"))
sys.path.insert(0, str(ROOT))

from test_short_waves import build_wave_spec, solve_wave_return_z3, verify_decimal_witness

EV = Path(__file__).resolve().parent.parent / "evidence"


def main():
    waves = [("w2_C11", [1, 1]), ("w2_C33", [3, 3]), ("w2_C1515", [15, 15])]
    results = []
    for name, c0 in waves:
        spec = build_wave_spec(c0)
        print(f"\n=== Z3 F=6 sweep: {name} (C0={c0}, tile={spec['tile']}) ===", flush=True)
        for n in range(2, 21):
            t0 = time.time()
            st, wit = solve_wave_return_z3(spec, n, 6, start_phase=0, timeout_ms=10000)
            dt = time.time() - t0
            print(f"  {name} F=6 n={n:2d}: {st:7s} [{dt:5.2f}s]", flush=True)
            results.append({"wave": name, "F": 6, "n": n, "status": st, "sec": round(dt, 2)})
            if st == "sat":
                ok = verify_decimal_witness(spec, wit, 6, 0)
                print(f"  !!! VERIFIED DECIMAL LYCHREL WITNESS !!! {name} n={n} A={wit} ok={ok}", flush=True)
                (EV / f"WITNESS_{name}_F6_n{n}.json").write_text(json.dumps({
                    "wave": name, "C0": c0, "tile": spec["tile"], "frames": 6, "prefix": wit, "verified": ok
                }, indent=2))
                return
            if st == "unknown" and n >= 12:
                break
    (EV / "z3_w2_F6.json").write_text(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
