"""Quick diagnostic:
1. Check how fast Z3 solves n=12 at F=2, 4, 6, 7, 8 + print s.statistics() (vars, clauses, conflicts)!
2. Test ZERO-EXTERIOR, ZERO-PULSE-ASSUMPTION leftstrip (pulse_map = None, ONLY col m pinned to 4-bit wave!)
   at m = 13 (n=26 pin=11), m = 14 (n=26 pin=0), m = 15 (n=26 pin=1), using Theorem A2 (LeftCore[5])!
   If UNSAT, rules out ALL 2^48 pulse profiles on col m-1 simultaneously with ZERO exterior assumptions!
"""
import json
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT / ".tmp" / "lyc48solver"))
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "research/agent_results/mixed-seam-prefix/2026-12-16_2117_agent/experiments"))
sys.path.insert(0, str(ROOT / "research/agent_results/mixed-seam-prefix/2026-12-17_0651_agent/experiments"))

import z3 as z
from ablation_unrestricted_n12 import test_config
from close_zero_ext_with_leftcore5 import solve_job

print("=== PART 1: n=12 survival F=2, 4, 5, 6, 7 ===", flush=True)
for F in (2, 4, 5, 6, 7):
    test_config(f"n=12 F={F} survive-only (halfstep)", n=12, F=F, impose_return=False, style="halfstep_inline", timeout_ms=15000)

print("\n=== PART 2: ZERO-EXTERIOR, ZERO-PULSE-ASSUMPTION leftstrip (pulse_map=None) + LeftCore[5]! ===", flush=True)
for (n, pin_col, m, t_sh) in [
    (26, 11, 13, 0),
    (26, 0,  14, 0),
    (26, 1,  15, 0),
]:
    r = solve_job((n, pin_col, m, t_sh, "FULL_UNRESTRICTED_PULSE", None, 90000))
    print(f"  ZERO-EXT ZERO-PULSE n={n} pin={pin_col:2d} m={m} t_sh={t_sh} -> {r['status']:7s} [{r['elapsed_sec']:6.2f}s]", flush=True)
