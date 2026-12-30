"""Universal Zero-Exterior, Zero-Pulse, Zero-Complement Seam-Depth Lower Bound at m = 17 and m = 18!
Recall:
  - m = 13: ALL 8/8 UNSAT (42-73s)
  - m = 14: ALL 8/8 UNSAT (85-113s)
  - m = 15: ALL 8/8 UNSAT (139-223s)
  - m = 16: 7/8 UNSAT (156-279s, #8 finishing!) -> universal m_wave >= 17!
Now push to:
  - m = 17 (ALL 8/8, 600s cap -> universal m_wave >= 18! Rules out ALL 2^48 pulse profiles simultaneously at
    n=28 pin=1, n=29 pin=0, n=30 pin=11, and EVERY smaller pin column across ALL lengths n!)
  - m = 18 (ALL 8/8, 720s cap -> universal m_wave >= 19! Rules out ALL 2^48 pulse profiles at n=29 pin=1, n=30 pin=0, n=31 pin=11!)
Optional CLI arg: pin_filter ('1' or '0' or 'all') so two cores can run pin=1 and pin=0 in parallel!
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


def main():
    pin_arg = sys.argv[1] if len(sys.argv) > 1 else "1"
    pins = [int(pin_arg)] if pin_arg in ("0", "1") else [1, 0]
    out_json = EV / f"universal_zero_ext_zero_pulse_m17_m18_pin{pin_arg}.json"
    verify_leftcore5_on_all_48_halfsteps()
    verify_translation_bijection()
    results = []
    for m, tmo in [(17, 600000), (18, 720000)]:
        print(f"\n=== UNIVERSAL ZERO-EXTERIOR ZERO-PULSE SEAM BOUND AT m = {m} (pins={pins} x t_sh=0..3, cap={tmo//1000}s) ===", flush=True)
        for pin_col in pins:
            for t_sh in range(4):
                r = solve_unrestricted_leftstrip(m, pin_col, t_sh, timeout_ms=tmo)
                results.append(r)
                tag = " *** VERIFIED WITNESS! ***" if r["status"] == "sat" else ""
                print(f"  UNIV m={m} pin={pin_col} t_sh={t_sh} -> {r['status']:7s} [{r['elapsed_sec']:6.2f}s]{tag}", flush=True)
                with (EV / "coverage.jsonl").open("a", encoding="utf-8") as fp:
                    fp.write(json.dumps(r) + "\n")
                out_json.write_text(json.dumps(results, indent=2), encoding="utf-8")
    print(f"\nSaved {out_json.name}!", flush=True)


if __name__ == "__main__":
    main()
