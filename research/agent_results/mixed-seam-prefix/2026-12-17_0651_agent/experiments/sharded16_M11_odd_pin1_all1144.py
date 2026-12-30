"""40% Compute Allocation (§1, §3.3):
16-Way Sharded M = 11 (n = 33 + L_loop) ODD PIN 1 (iso_t13, paired_13_37, only_t37)
Against ALL 1,144 Attached Exterior States (71-72 states/shard, 180s/shard)!
Ready to deploy on task-3903's freed core right after M = 10 iso_t13 t_sh = 3 closes (ZERO overlap with task-3952!).
Note: M = 11 wo = 1 neither is subsumed by M = 10 wo = 0 FULL UNRESTRICTED (queued in task-3826 Stage 3!).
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
OUT_JSON = EV / "sharded16_M11_odd_pin1_all1144.json"


def main():
    codes = sorted(json.loads((CKPT / "attached_1144_states.json").read_text(encoding="utf-8"))["codes32"], key=lambda c: c & 0xFFFF)
    assert len(codes) == 1144
    modes = [
        (1, "iso_t13",      {13: 15}),
        (1, "paired_13_37", {13: 15, 37: 3}),
        (1, "only_t37",     {37: 3}),
    ]
    print("Launching 16-way sharded M=11 ODD PIN 1 (iso_t13, paired_13_37, only_t37) against ALL 1,144 states (180s/shard)...", flush=True)
    results = []
    for wo, m_name, pmap in modes:
        for t_sh in range(4):
            r = run_w5_case_16way(codes, 11, wo, t_sh, m_name, pmap, timeout_ms=180000)
            results.append(r)
            OUT_JSON.write_text(json.dumps(results, indent=2), encoding="utf-8")
    print("\nSaved evidence/sharded16_M11_odd_pin1_all1144.json!", flush=True)


if __name__ == "__main__":
    main()
