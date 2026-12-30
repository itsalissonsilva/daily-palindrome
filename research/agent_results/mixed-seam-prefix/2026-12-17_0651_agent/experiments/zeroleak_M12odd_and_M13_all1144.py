"""40% Compute Allocation — ZERO-LEAK Process-Recycled (Pool(2, maxtasksperchild=4)) M = 12 Odd Pin 1 & M = 13!
Pivoted cleanly from task-4234 right after M = 12 even pin 0 closed ALL 32/32 = 512/512 shards UNSAT!
ZERO overlap with task-4271 (which closes M = 11 odd pin 1, 20-cycles M = 12 odd pin 1, 20-cycles M = 13, and 1,144-state M = 13 ev_5/ev_56)!

Stage 1: M = 12 (n = 34 + L_loop!) ODD PIN 1 (iso_t13, paired_13_37, only_t37 — 12 cases x 16 shards, auto 2-way split)
  against ALL 1,144 attached exterior states!
Stage 2: M = 13 (n = 35 + L_loop!) EVEN PIN 0 remaining 6 modes (ev_29, ev_30_31, ev_29_30, ev_29_31, ev_67, ev_57)
  against ALL 1,144 attached exterior states!
"""
import json
import multiprocessing
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT / ".tmp" / "lyc48solver"))
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "research/agent_results/mixed-seam-prefix/2026-12-16_2117_agent/experiments"))
sys.path.insert(0, str(ROOT / "research/agent_results/mixed-seam-prefix/2026-12-17_0651_agent/experiments"))

from zeroleak_close_M12_and_M11odd import run_case_zeroleak

RUN = Path(__file__).resolve().parent.parent
EV = RUN / "evidence"
CKPT = RUN / "checkpoints"
OUT_JSON = EV / "zeroleak_M12odd_and_M13_all1144.json"


def main():
    codes = sorted(json.loads((CKPT / "attached_1144_states.json").read_text(encoding="utf-8"))["codes32"], key=lambda c: c & 0xFFFF)
    assert len(codes) == 1144
    sh16 = [codes[(i * len(codes)) // 16 : ((i + 1) * len(codes)) // 16] for i in range(16)]

    jobs = [
        # Stage 1: M = 12 ODD PIN 1 against ALL 1,144 attached exterior states!
        (12, 1, 0, "paired_13_37", {13: 15, 37: 3}),
        (12, 1, 1, "paired_13_37", {13: 15, 37: 3}),
        (12, 1, 2, "paired_13_37", {13: 15, 37: 3}),
        (12, 1, 3, "paired_13_37", {13: 15, 37: 3}),
        (12, 1, 0, "only_t37",     {37: 3}),
        (12, 1, 1, "only_t37",     {37: 3}),
        (12, 1, 2, "only_t37",     {37: 3}),
        (12, 1, 3, "only_t37",     {37: 3}),
        (12, 1, 0, "iso_t13",      {13: 15}),
        (12, 1, 1, "iso_t13",      {13: 15}),
        (12, 1, 2, "iso_t13",      {13: 15}),
        (12, 1, 3, "iso_t13",      {13: 15}),
        # Stage 2: M = 13 EVEN PIN 0 remaining 6 modes (zero overlap with task-4271's ev_5 & ev_56!)
        (13, 0, 0, "ev_29",        {29: 1}),
        (13, 0, 1, "ev_29",        {29: 1}),
        (13, 0, 2, "ev_29",        {29: 1}),
        (13, 0, 3, "ev_29",        {29: 1}),
        (13, 0, 0, "ev_29_30",     {29: 1, 30: 17}),
        (13, 0, 1, "ev_29_30",     {29: 1, 30: 17}),
        (13, 0, 2, "ev_29_30",     {29: 1, 30: 17}),
        (13, 0, 3, "ev_29_30",     {29: 1, 30: 17}),
        (13, 0, 0, "ev_29_31",     {29: 1, 31: 14}),
        (13, 0, 1, "ev_29_31",     {29: 1, 31: 14}),
        (13, 0, 2, "ev_29_31",     {29: 1, 31: 14}),
        (13, 0, 3, "ev_29_31",     {29: 1, 31: 14}),
        (13, 0, 0, "ev_30_31",     {30: 17, 31: 14}),
        (13, 0, 1, "ev_30_31",     {30: 17, 31: 14}),
        (13, 0, 2, "ev_30_31",     {30: 17, 31: 14}),
        (13, 0, 3, "ev_30_31",     {30: 17, 31: 14}),
        (13, 0, 0, "ev_67",        {6: 1, 7: 4}),
        (13, 0, 1, "ev_67",        {6: 1, 7: 4}),
        (13, 0, 2, "ev_67",        {6: 1, 7: 4}),
        (13, 0, 3, "ev_67",        {6: 1, 7: 4}),
        (13, 0, 0, "ev_57",        {5: 17, 7: 4}),
        (13, 0, 1, "ev_57",        {5: 17, 7: 4}),
        (13, 0, 2, "ev_57",        {5: 17, 7: 4}),
        (13, 0, 3, "ev_57",        {5: 17, 7: 4}),
    ]
    results = []
    print(f"Launching ZERO-LEAK Pool(2, maxtasksperchild=4) on M=12 odd pin 1 + M=13 even pin 0 ({len(jobs)} cases)...", flush=True)
    ctx = multiprocessing.get_context("spawn")
    with ctx.Pool(processes=2, maxtasksperchild=4) as pool:
        for M, wo, t_sh, mode_name, pmap in jobs:
            r = run_case_zeroleak(pool, sh16, M, wo, t_sh, mode_name, pmap, skip_shards=None, timeout_ms=210000)
            results.append(r)
            OUT_JSON.write_text(json.dumps(results, indent=2), encoding="utf-8")
    print("\nSaved evidence/zeroleak_M12odd_and_M13_all1144.json!", flush=True)


if __name__ == "__main__":
    main()
