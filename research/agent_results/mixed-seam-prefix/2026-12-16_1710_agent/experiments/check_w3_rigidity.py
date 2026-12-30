"""Test strip rigidity on w3_C0_14_0 (C0 = [0, 14, 0], tile = [9,0,14,0,9,18,4,18],
L = 8, P_frames = 12, min_F = 24 frames = P_pairs = 48)!
Check both j_pin = 0 and j_pin = 1 at free = 5, 6, 7, 8!
"""
import json
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT / ".tmp" / "lyc48solver"))
sys.path.insert(0, str(ROOT))

import z3 as z
from strip_rigidity_turbo import ring_history_and_right_carries, test_turbo_strip

EV = Path(__file__).resolve().parent.parent / "evidence"


def main():
    tile = [9, 0, 14, 0, 9, 18, 4, 18]
    P = 48
    out = []
    # First test any_t at free = 6, 8 for j_pin = 0, 1, 2, 3 (covers all 8 by complement symmetry!)
    for jp in range(4):
        for fr in (6, 8):
            st, dt = test_turbo_strip("w3_C0_14_0", tile, P, fr, j_pin_mod=jp, unit_t0=None, timeout_ms=20000)
            out.append({"j_pin": jp, "free": fr, "status": st, "sec": round(dt, 2)})
            if st in ("unsat", "unknown"):
                break
    (EV / "w3_C0_14_0_rigidity.json").write_text(json.dumps(out, indent=2))
    print("DONE!", flush=True)


if __name__ == "__main__":
    main()
