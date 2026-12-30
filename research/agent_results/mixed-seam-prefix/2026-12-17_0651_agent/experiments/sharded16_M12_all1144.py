"""40% Compute Allocation (§1, §3.4):
16-Way Sharded M = 12 (n = 34 + L_loop — BEYOND n = 33!) Against ALL 1,144 Attached Exterior States!
Recall:
  - M = 11 ev_30_31 (4/4 = 64/64 shards) & M = 11 ev_5 (4/4 = 64/64 shards) BOTH CLOSED 100% UNSAT on all 1,144 states!
  - M = 12 on both 20-cycles closed ev_5 (34-45s), ev_29 (57-103s), ev_30_31 (60-97s) ALL 12/12 UNSAT!
Now push M = 12 (ev_5, ev_29, ev_30_31, ev_67) against ALL 1,144 attached exterior states (16-way car16-sorted sharding,
71-72 states/shard, 180s/shard) — ZERO overlap with task-3870 (M=11 Part 2) or task-3716 (M=10)!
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
OUT_JSON = EV / "sharded16_M12_all1144.json"


def main():
    codes = sorted(json.loads((CKPT / "attached_1144_states.json").read_text(encoding="utf-8"))["codes32"], key=lambda c: c & 0xFFFF)
    assert len(codes) == 1144
    modes = [
        (0, "ev_5",     {5: 17}),
        (0, "ev_29",    {29: 1}),
        (0, "ev_30_31", {30: 17, 31: 14}),
        (0, "ev_67",    {6: 1,  7: 4}),
    ]
    print("Launching 16-way sharded M=12 (n=34 + L_loop) against ALL 1,144 attached exterior states (180s/shard)...", flush=True)
    results = []
    for wo, m_name, pmap in modes:
        for t_sh in range(4):
            r = run_w5_case_16way(codes, 12, wo, t_sh, m_name, pmap, timeout_ms=180000)
            results.append(r)
            OUT_JSON.write_text(json.dumps(results, indent=2), encoding="utf-8")
    print("\nSaved evidence/sharded16_M12_all1144.json!", flush=True)


if __name__ == "__main__":
    main()
