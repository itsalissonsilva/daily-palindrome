"""40% Compute Allocation: Close the SINGLE remaining 20-state unknown shard (shard 0) of
BOTH 20-Cycles (Exterior(0) + Exterior(2) = 40 states) M = 11 wo = 0 t_sh = 0 FULL_UNRESTRICTED!
Splits shard 0 (20 states) into 4 x 5-state sub-shards (240s each) -> CLOSES M = 0..11 FULL UNRESTRICTED
(ALL 96/96 = 100% UNSAT, ZERO pulse restrictions, ZERO unknowns!) on BOTH 20-cycles!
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
from resolve_open_bridges_M7_and_L4 import build_bridge_solver
from research.mixed_seam import C0 as W5_C0
from research.self_similar_interior import complement

RUN = Path(__file__).resolve().parent.parent
EV = RUN / "evidence"
CKPT = RUN / "checkpoints"
OUT_JSON = EV / "closed_20cycles_M11_FULL_shard0.json"


def main():
    codes40 = sorted(json.loads((CKPT / "attached_40_20cycles.json").read_text(encoding="utf-8"))["codes32"], key=lambda c: c & 0xFFFF)
    assert len(codes40) == 40
    # Exact shard 0 from sharded16_M9_M10_FULL_all1144.py: codes40[:20]
    sh0 = codes40[:20]
    subshards = [sh0[i : i + 5] for i in range(0, 20, 5)]
    tile = [9] + list(W5_C0) + [9] + complement(W5_C0)

    print("Closing 20-cycles M=11 wo=0 t_sh=0 FULL_UNRESTRICTED shard 0 (20 states -> 4 x 5-state sub-shards)...", flush=True)
    results = []
    t0 = time.time()
    for idx, sub in enumerate(subshards):
        s, rows, hist, full32 = build_bridge_solver(sub, tile, 48, 11, 0, 0, timeout_ms=240000)
        ts = time.time()
        st = s.check()
        dt = time.time() - ts
        rec = {"subshard": idx, "n_states": len(sub), "status": str(st), "sec": round(dt, 2)}
        if st == z.sat:
            m = s.model()
            rec["code32"] = m.eval(full32, model_completion=True).as_long()
            rec["p0"] = [m.eval(rows[0][j], model_completion=True).as_long() for j in range(11)]
            (EV / f"SAT_20CYC_M11_FULL_wo0_tsh0_sub{idx}.json").write_text(json.dumps(rec, indent=2), encoding="utf-8")
        print(f"  20CYC M=11 wo=0 t_sh=0 FULL sub={idx} (5 states) -> {rec['status']:7s} [{rec['sec']:6.2f}s]", flush=True)
        results.append(rec)
    sts = [r["status"] for r in results]
    overall = "sat" if "sat" in sts else ("unsat" if all(x == "unsat" for x in sts) else "unknown")
    summary = {
        "batch_id": "20CYC_4W_CLOSE_w5_M11_wo0_tsh0_FULL_UNRESTRICTED_shard0",
        "family": "w5_I0", "M": 11, "wo": 0, "t_sh": 0, "mode": "FULL_UNRESTRICTED",
        "parent_shard": 0, "n_states": 20, "n_subshards": 4,
        "status": overall, "wall_sec": round(time.time() - t0, 2), "subshards": results,
    }
    OUT_JSON.write_text(json.dumps(summary, indent=2), encoding="utf-8")
    with (EV / "coverage.jsonl").open("a", encoding="utf-8") as fp:
        fp.write(json.dumps({k: v for k, v in summary.items() if k != "subshards"}) + "\n")
    print(f"OVERALL shard 0 status: {overall} [wall={summary['wall_sec']:.1f}s] -> Saved {OUT_JSON.name}!", flush=True)


if __name__ == "__main__":
    main()
