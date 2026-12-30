"""Uncontended QF_BV replay verification of T24_unrestricted_pass2_n{29,30,31}_tsh0_alast3.smt2 (300s budget)."""
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT / ".tmp" / "lyc48solver"))
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "research/agent_results/mixed-seam-prefix/2026-12-17_0651_agent/experiments"))

import z3 as z
from primary_T24_unrestricted_pass2 import solve_unrestricted_branch

CKPT = Path(__file__).resolve().parent.parent / "checkpoints"

for n in (30, 29, 31):
    # 1. Exact in-memory replay (300s)
    r = solve_unrestricted_branch((n, 0, 3, 300000, False))
    print(f"UNCONTENDED IN-MEMORY n={n} t_sh=0 a_last=3: {r['status']} [{r['elapsed_sec']}s]", flush=True)
    # 2. Exact from_file replay of saved SMT-LIB2 (300s)
    p = CKPT / f"T24_unrestricted_pass2_n{n}_tsh0_alast3.smt2"
    s = z.SolverFor("QF_BV")
    s.set(timeout=300000)
    s.from_file(str(p))
    t0 = time.time()
    st = s.check()
    print(f"UNCONTENDED FROM_FILE {p.name}: {st} [{time.time() - t0:.2f}s]", flush=True)
