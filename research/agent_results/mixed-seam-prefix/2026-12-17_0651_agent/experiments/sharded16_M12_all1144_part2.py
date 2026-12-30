"""40% Compute Allocation (§1, §3.4):
16-Way Sharded M = 12 (n = 34 + L_loop — BEYOND n = 33!) Against ALL 1,144 Attached Exterior States — Part 2!
Sweeps the remaining 4 even-pin-0 modes (ev_29_30, ev_29_31, ev_56, ev_57 x 4 shifts, 71-72 states/shard, 180s/shard)
with ZERO overlap against task-3921 (which covers ev_5, ev_29, ev_30_31, ev_67) -> closes ALL 32/32 of M = 12 even pin 0!
"""
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT / ".tmp" / "lyc48solver"))
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "research/agent_results/mixed-seam-prefix/2026-12-16_2117_agent/experiments"))
sys.path.insert(0, str(ROOT / "research/agent_results/mixed-seam-prefix/2026-12-17_0651_agent/experiments"))

from sharded16_M11_and_w6M4 import run_w5_case_16way

RUN = Path(__file__).resolve().parent.parent
EV = RUN / "evidence"
CKPT = RUN / "checkpoints"
OUT_JSON = EV / "sharded16_M12_all1144_part2.json"


def main():
    codes = sorted(json.loads((CKPT / "attached_1144_states.json").read_text(encoding="utf-8"))["codes32"], key=lambda c: c & 0xFFFF)
    assert len(codes) == 1144
    modes = [
        (0, "ev_29_30", {29: 1, 30: 17}),
        (0, "ev_29_31", {29: 1, 31: 14}),
        (0, "ev_56",    {5: 17, 6: 1}),
        (0, "ev_57",    {5: 17, 7: 4}),
    ]
    print("Launching 16-way sharded M=12 Part 2 (ev_29_30, ev_29_31, ev_56, ev_57) against ALL 1,144 states (180s/shard)...", flush=True)
    results = []
    for wo, m_name, pmap in modes:
        for t_sh in range(4):
            r = run_w5_case_16way(codes, 12, wo, t_sh, m_name, pmap, timeout_ms=180000)
            results.append(r)
            OUT_JSON.write_text(json.dumps(results, indent=2), encoding="utf-8")
    print("\nSaved evidence/sharded16_M12_all1144_part2.json!", flush=True)


if __name__ == "__main__":
    main()
