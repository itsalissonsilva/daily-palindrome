"""40% Compute Allocation — ZERO-LEAK Process-Recycled (Pool(2, maxtasksperchild=4)) M = 13 (32/32) & M = 14!
Stage 0: Close the SINGLE remaining 20-state shard (shard 0 -> 4 x 5-state sub-shards) of
  BOTH 20-Cycles M = 12 wo = 1 t_sh = 3 only_t37 -> COMPLETES ALL 48/48 OF M = 12 ON BOTH 20-CYCLES (0 unknowns!!).
Stage 1: Complete ALL remaining 24 cases (ev_29_31, ev_29_30, ev_29, ev_30_31, ev_67, ev_57) of
  M = 13 (n = 35 + L_loop!) EVEN PIN 0 against ALL 1,144 attached exterior states!
  (ev_5 & ev_56 ALREADY 8/8 = 128/128 shards UNSAT in 201-409s! -> COMPLETES ALL 32/32 OF M = 13 EVEN PIN 0!)
Stage 2: Push to M = 14 (n = 36 + L_loop — THREE FULL STEPS BEYOND n = 33!!) on BOTH 20-cycles (32/32 even pin 0)
  and ALL 1,144 states (ev_5, ev_56)!
"""
import json
import multiprocessing
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT / ".tmp" / "lyc48solver"))
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "research/agent_results/mixed-seam-prefix/2026-12-16_2117_agent/experiments"))
sys.path.insert(0, str(ROOT / "research/agent_results/mixed-seam-prefix/2026-12-17_0651_agent/experiments"))

from zeroleak_close_M12_and_M11odd import run_case_zeroleak, solve_one_unit
from zeroleak_M11odd_and_M12_20cyc_and_M13 import run_20cyc_2way_zeroleak

RUN = Path(__file__).resolve().parent.parent
EV = RUN / "evidence"
CKPT = RUN / "checkpoints"
OUT_JSON = EV / "zeroleak_M13_all1144_and_M14.json"


def main():
    codes1144 = sorted(json.loads((CKPT / "attached_1144_states.json").read_text(encoding="utf-8"))["codes32"], key=lambda c: c & 0xFFFF)
    codes40 = sorted(json.loads((CKPT / "attached_40_20cycles.json").read_text(encoding="utf-8"))["codes32"], key=lambda c: c & 0xFFFF)
    sh16 = [codes1144[(i * len(codes1144)) // 16 : ((i + 1) * len(codes1144)) // 16] for i in range(16)]
    sh2 = [codes40[:20], codes40[20:]]

    results = []
    ctx = multiprocessing.get_context("spawn")
    with ctx.Pool(processes=2, maxtasksperchild=4) as pool:
        print("=== STAGE 0: CLOSE FINAL 20-STATE SHARD OF 20-CYCLES M = 12 wo = 1 t_sh = 3 only_t37 (4 x 5-state!) ===", flush=True)
        sh0 = codes40[:20]
        subs = [sh0[i : i + 5] for i in range(0, 20, 5)]
        t0 = time.time()
        tasks = [(subs[i], 12, 1, 3, "only_t37", {37: 3}, f"0_{i}", 240000) for i in range(4)]
        sres = pool.map(solve_one_unit, tasks)
        sts = [r["status"] for r in sres]
        ov = "sat" if "sat" in sts else ("unsat" if all(x == "unsat" for x in sts) else "unknown")
        r0 = {
            "batch_id": "zl20cyc_4w_close_M12_wo1_tsh3_only_t37_sh0",
            "family": "w5_I0", "M": 12, "wo": 1, "t_sh": 3, "mode": "only_t37",
            "n_exterior_states": 20, "n_shards": 4, "status": ov,
            "wall_sec": round(time.time() - t0, 2), "shards": sres,
        }
        print(f"  20CYC4W M=12 wo=1 t_sh=3 only_t37 sh0 -> {ov:7s} (U={sts.count('unsat')}/4) [wall={r0['wall_sec']:6.1f}s]", flush=True)
        with (EV / "coverage.jsonl").open("a", encoding="utf-8") as fp:
            fp.write(json.dumps({k: v for k, v in r0.items() if k != "shards"}) + "\n")
        results.append(r0)
        OUT_JSON.write_text(json.dumps(results, indent=2), encoding="utf-8")

        print("\n=== STAGE 1: COMPLETE ALL REMAINING 24 CASES OF M = 13 EVEN PIN 0 ON ALL 1,144 STATES! ===", flush=True)
        m13_modes = [
            ("ev_29_31", {29: 1, 31: 14}),
            ("ev_29_30", {29: 1, 30: 17}),
            ("ev_29",    {29: 1}),
            ("ev_30_31", {30: 17, 31: 14}),
            ("ev_67",    {6: 1,  7: 4}),
            ("ev_57",    {5: 17, 7: 4}),
        ]
        for m_name, pmap in m13_modes:
            for t_sh in range(4):
                r = run_case_zeroleak(pool, sh16, 13, 0, t_sh, m_name, pmap, skip_shards=None, timeout_ms=210000)
                results.append(r)
                OUT_JSON.write_text(json.dumps(results, indent=2), encoding="utf-8")

        print("\n=== STAGE 2: M = 14 (n = 36 + L_loop!) ON BOTH 20-CYCLES + ALL 1,144 STATES (ev_5, ev_56) ===", flush=True)
        all_ev_modes = [
            ("ev_5",     {5: 17}),
            ("ev_56",    {5: 17, 6: 1}),
            ("ev_29_31", {29: 1, 31: 14}),
            ("ev_29_30", {29: 1, 30: 17}),
            ("ev_29",    {29: 1}),
            ("ev_30_31", {30: 17, 31: 14}),
            ("ev_67",    {6: 1,  7: 4}),
            ("ev_57",    {5: 17, 7: 4}),
        ]
        for m_name, pmap in all_ev_modes:
            for t_sh in range(4):
                r = run_20cyc_2way_zeroleak(pool, sh2, 14, 0, t_sh, m_name, pmap, timeout_ms=210000)
                results.append(r)
                OUT_JSON.write_text(json.dumps(results, indent=2), encoding="utf-8")
        for m_name, pmap in [("ev_5", {5: 17}), ("ev_56", {5: 17, 6: 1})]:
            for t_sh in range(4):
                r = run_case_zeroleak(pool, sh16, 14, 0, t_sh, m_name, pmap, skip_shards=None, timeout_ms=210000)
                results.append(r)
                OUT_JSON.write_text(json.dumps(results, indent=2), encoding="utf-8")

    print("\nSaved evidence/zeroleak_M13_all1144_and_M14.json!", flush=True)


if __name__ == "__main__":
    main()
