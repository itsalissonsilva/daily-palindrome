"""Universal Zero-Exterior, Zero-Pulse, Zero-Complement Seam-Depth Lower Bound at m = 15 and m = 16!
Recall:
  - m = 13: ALL 8/8 PROVED UNSAT (42-73s each, 8 SMT-LIB2 certificates saved -> m_wave >= 14)!
  - m = 14: ALL 8/8 PROVED UNSAT (85-113s each, 8 SMT-LIB2 certificates saved -> m_wave >= 15)!
Now push to:
  - m = 15 (ALL 8/8, 360s cap -> universal m_wave >= 16! Rules out ALL 2^48 pulse profiles on n=26 pin=1, n=27 pin=0, n=28 pin=11!)
  - m = 16 (ALL 8/8, 480s cap -> universal m_wave >= 17! Rules out ALL 2^48 pulse profiles on n=27 pin=1, n=28 pin=0, n=29 pin=11!)
Saves SMT-LIB2 certificates for every solved UNSAT case and logs to evidence/coverage.jsonl.
"""
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT / ".tmp" / "lyc48solver"))
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "research/agent_results/mixed-seam-prefix/2026-12-16_2117_agent/experiments"))
sys.path.insert(0, str(ROOT / "research/agent_results/mixed-seam-prefix/2026-12-17_0651_agent/experiments"))

from universal_zero_ext_zero_pulse_seam_bound import (
    solve_unrestricted_leftstrip, verify_leftcore5_on_all_48_halfsteps, verify_translation_bijection,
)

RUN = Path(__file__).resolve().parent.parent
EV = RUN / "evidence"
OUT_JSON = EV / "universal_zero_ext_zero_pulse_m15_m16.json"


def main():
    verify_leftcore5_on_all_48_halfsteps()
    verify_translation_bijection()
    results = []
    for m, tmo in [(15, 360000), (16, 480000)]:
        print(f"\n=== UNIVERSAL ZERO-EXTERIOR ZERO-PULSE SEAM BOUND AT m = {m} (pin=0,1 x t_sh=0..3, cap={tmo//1000}s) ===", flush=True)
        for pin_col in (1, 0):
            for t_sh in range(4):
                r = solve_unrestricted_leftstrip(m, pin_col, t_sh, timeout_ms=tmo)
                results.append(r)
                tag = " *** VERIFIED WITNESS! ***" if r["status"] == "sat" else ""
                print(f"  UNIV m={m} pin={pin_col} t_sh={t_sh} -> {r['status']:7s} [{r['elapsed_sec']:6.2f}s]{tag}", flush=True)
                with (EV / "coverage.jsonl").open("a", encoding="utf-8") as fp:
                    fp.write(json.dumps(r) + "\n")
                OUT_JSON.write_text(json.dumps(results, indent=2), encoding="utf-8")
    print("\nSaved evidence/universal_zero_ext_zero_pulse_m15_m16.json!", flush=True)


if __name__ == "__main__":
    main()
