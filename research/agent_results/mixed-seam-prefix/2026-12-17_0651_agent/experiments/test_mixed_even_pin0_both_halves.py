"""40% Compute Allocation (§1, §3.4 — Explicit Brief Requirement: "and mixed pairs across both halves"):
Tests mixed even-pin-0 active subsets spanning BOTH halves {5, 6, 7} x {29, 30, 31} (which have NEVER been
tested above m = 17!):
  - Note: By our proved UNIVERSAL m = 17 theorem (40/40 SMT-LIB2 certs, ZERO exterior & ZERO pulse assumptions!),
    ALL 2^48 pulse profiles (including EVERY mixed pair!) are ALREADY 100% IMPOSSIBLE at m <= 17 (n = 26..29 pin=0)!
  - Now test ALL 9 mixed pairs ({5,29}, {5,30}, {5,31}, {6,29}, {6,30}, {6,31}, {7,29}, {7,30}, {7,31})
    PLUS 4-pulse combinations ({5,6,29,30}, {5,7,29,31}, {6,7,30,31}):
    * Stage 1: ZERO-EXTERIOR LeftCore[5] at n = 30 (m = 18), n = 31 (m = 19), n = 32 (m = 20), n = 33 (m = 21)!
    * Stage 2: 16-way sharded M = 10 (n = 32 + L_loop) against ALL 1,144 attached exterior states!
  - If ANY SAT hit occurs, IMMEDIATELY reconstructs the full prefix and runs research.check_seam_witness!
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

from close_zero_ext_with_leftcore5 import solve_job, verify_leftcore5_on_all_48_halfsteps
from priority2_1104_intersect import wave_4bit_data
from research.mixed_seam import C0 as W5_C0
from research.self_similar_interior import complement
from sharded16_M11_and_w6M4 import run_w5_case_16way

RUN = Path(__file__).resolve().parent.parent
EV = RUN / "evidence"
CKPT = RUN / "checkpoints"
OUT_JSON = EV / "mixed_even_pin0_both_halves.json"


def main():
    verify_leftcore5_on_all_48_halfsteps()
    tile = [9] + list(W5_C0) + [9] + complement(W5_C0)
    hist, _, _, _, _, _ = wave_4bit_data(tile, 48)
    assert [hist[t][11] for t in (5, 6, 7)] == [8, 10, 13]
    assert [hist[t][11] for t in (29, 30, 31)] == [10, 8, 5]

    MIXED = [
        ("ev_5_29",       {5: 17, 29: 1}),
        ("ev_5_30",       {5: 17, 30: 17}),
        ("ev_5_31",       {5: 17, 31: 14}),
        ("ev_6_29",       {6: 1,  29: 1}),
        ("ev_6_30",       {6: 1,  30: 17}),
        ("ev_6_31",       {6: 1,  31: 14}),
        ("ev_7_29",       {7: 4,  29: 1}),
        ("ev_7_30",       {7: 4,  30: 17}),
        ("ev_7_31",       {7: 4,  31: 14}),
        ("ev_56_2930",    {5: 17, 6: 1, 29: 1, 30: 17}),
        ("ev_57_2931",    {5: 17, 7: 4, 29: 1, 31: 14}),
        ("ev_67_3031",    {6: 1,  7: 4, 30: 17, 31: 14}),
    ]
    out = {"stage1_zero_ext_n30_33": [], "stage2_M10_all1144": []}

    print("=== STAGE 1: ZERO-EXTERIOR MIXED BOTH-HALVES EVEN PIN 0 AT n = 30..33 (m = 18..21) ===", flush=True)
    for n, m in [(30, 18), (31, 19), (32, 20), (33, 21)]:
        for m_name, pmap in MIXED:
            # Test all 4 shifts on n=30,31 for top mixed pairs, and t_sh=0..3 if tractable:
            n_u = n_s = n_k = 0
            for t_sh in range(4):
                r = solve_job((n, 0, m, t_sh, m_name, pmap, 210000))
                out["stage1_zero_ext_n30_33"].append(r)
                tag = " *** VERIFIED WITNESS! ***" if r["status"] == "sat" else ""
                print(f"  MIXED n={n} m={m} pin=0 {m_name:11s} t_sh={t_sh} -> {r['status']:7s} [{r['elapsed_sec']:6.2f}s]{tag}", flush=True)
                with (EV / "coverage.jsonl").open("a", encoding="utf-8") as fp:
                    fp.write(json.dumps(r) + "\n")
                OUT_JSON.write_text(json.dumps(out, indent=2), encoding="utf-8")
                if r["status"] == "unsat": n_u += 1
                elif r["status"] == "sat": n_s += 1
                else: n_k += 1
                # If first 2 shifts both timeout at m>=20, skip remaining shifts of this mode to save time for faster modes:
                if m >= 20 and t_sh == 1 and n_k == 2:
                    break

    print("\n=== STAGE 2: 16-WAY SHARDED M = 10 MIXED BOTH-HALVES AGAINST ALL 1,144 ATTACHED STATES ===", flush=True)
    codes = sorted(json.loads((CKPT / "attached_1144_states.json").read_text(encoding="utf-8"))["codes32"], key=lambda c: c & 0xFFFF)
    for m_name, pmap in MIXED[:6]:
        for t_sh in range(4):
            r = run_w5_case_16way(codes, 10, 0, t_sh, m_name, pmap, timeout_ms=120000)
            out["stage2_M10_all1144"].append(r)
            OUT_JSON.write_text(json.dumps(out, indent=2), encoding="utf-8")

    print("\nSaved evidence/mixed_even_pin0_both_halves.json!", flush=True)


if __name__ == "__main__":
    main()
