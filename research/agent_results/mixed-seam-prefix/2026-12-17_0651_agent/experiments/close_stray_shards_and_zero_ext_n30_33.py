"""Surgical Zero-Unknown Closure + §3.4 Zero-Exterior Even Pin 0 Sweep (n = 30..33)!
Stage 1: Re-verify n=33 m=21 ev_7_29 t_sh=0 (0.36s RAM-blip unknown -> closes ALL 288/288 mixed both-halves pairs across n=26..33!)
Stage 2: Close ALL 8 stray unknown shards across M=10 FULL, M=11 ev_56, M=11 iso_t13, M=12 ev_30_31!
Stage 3: Sweep remaining single-half even-pin-0 modes (ev_29, ev_30_31, ev_67, ev_29_30, ev_29_31, ev_57, ev_56)
  at n = 30..33 (m = 18..21) with ZERO exterior assumptions (proved Theorem A2 LeftCore[5] only)!
Calls gc.collect() after every solve to keep RAM minimal!
"""
import gc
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
from close_zero_ext_with_leftcore5 import solve_job, verify_leftcore5_on_all_48_halfsteps
from resolve_open_bridges_M7_and_L4 import build_bridge_solver
from research.mixed_seam import C0 as W5_C0
from research.self_similar_interior import complement

RUN = Path(__file__).resolve().parent.parent
EV = RUN / "evidence"
CKPT = RUN / "checkpoints"
OUT_JSON = EV / "closed_stray_shards_and_zero_ext_n30_33.json"


def solve_subshard(codes_sub, M, wo, t_sh, mode_name, pulse_map, timeout_ms, tag):
    tile = [9] + list(W5_C0) + [9] + complement(W5_C0)
    s, rows, hist, full32 = build_bridge_solver(codes_sub, tile, 48, M, wo, t_sh, timeout_ms=timeout_ms)
    if pulse_map is not None:
        jm = (wo - 1) % 12
        for t in range(48):
            s.add(rows[t][M - 1] == z.BitVecVal(pulse_map.get(t, hist[t][jm]), 5))
    ts = time.time()
    st = s.check()
    dt = time.time() - ts
    sr = {"n_states": len(codes_sub), "status": str(st), "sec": round(dt, 2)}
    if st == z.sat:
        m = s.model()
        sr["code32"] = m.eval(full32, model_completion=True).as_long()
        sr["p0"] = [m.eval(rows[0][j], model_completion=True).as_long() for j in range(M)]
        (EV / f"SAT_CLOSE_{tag}.json").write_text(json.dumps(sr, indent=2), encoding="utf-8")
    del s, rows, hist, full32
    gc.collect()
    return sr


def main():
    verify_leftcore5_on_all_48_halfsteps()
    codes = sorted(json.loads((CKPT / "attached_1144_states.json").read_text(encoding="utf-8"))["codes32"], key=lambda c: c & 0xFFFF)
    assert len(codes) == 1144
    sh16 = [codes[(i * len(codes)) // 16 : ((i + 1) * len(codes)) // 16] for i in range(16)]

    out = {"stage1_mixed_n33_fix": [], "stage2_stray_shards": [], "stage3_zero_ext_single_half": []}

    print("=== STAGE 1: RE-VERIFY n=33 m=21 pin=0 ev_7_29 t_sh=0 (0.36s RAM-blip!) ===", flush=True)
    r1 = solve_job((33, 0, 21, 0, "ev_7_29", {7: 4, 29: 1}, 240000))
    gc.collect()
    out["stage1_mixed_n33_fix"].append(r1)
    print(f"  REVERIFY MIXED n=33 m=21 pin=0 ev_7_29 t_sh=0 -> {r1['status']:7s} [{r1['elapsed_sec']:6.2f}s]", flush=True)
    with (EV / "coverage.jsonl").open("a", encoding="utf-8") as fp:
        fp.write(json.dumps(r1) + "\n")
    OUT_JSON.write_text(json.dumps(out, indent=2), encoding="utf-8")

    print("\n=== STAGE 2: CLOSE ALL 8 STRAY UNKNOWN SHARDS (M=10 FULL, M=11, M=12) ===", flush=True)
    stray_jobs = [
        # (M, wo, t_sh, mode, pmap, shard_idx, n_sub, timeout_ms)
        (10, 0, 3, "FULL_UNRESTRICTED", None,           7,  2, 240000),
        (10, 0, 3, "FULL_UNRESTRICTED", None,           9,  2, 240000),
        (10, 1, 1, "FULL_UNRESTRICTED", None,           0,  1, 240000),
        (10, 1, 1, "FULL_UNRESTRICTED", None,           1,  1, 240000),
        (11, 0, 2, "ev_56",             {5: 17, 6: 1}, 14,  1, 240000),
        (11, 0, 2, "ev_56",             {5: 17, 6: 1}, 15,  1, 240000),
        (11, 1, 1, "iso_t13",           {13: 15},      10,  2, 240000),
        (12, 0, 0, "ev_30_31",          {30: 17, 31: 14}, 8, 1, 240000),
    ]
    for M, wo, t_sh, m_name, pmap, sh_idx, n_sub, tmo in stray_jobs:
        sh = sh16[sh_idx]
        subs = [sh[(i * len(sh)) // n_sub : ((i + 1) * len(sh)) // n_sub] for i in range(n_sub)]
        t0 = time.time()
        sres = []
        for si, sub in enumerate(subs):
            tag = f"M{M}_wo{wo}_tsh{t_sh}_{m_name}_sh{sh_idx}_sub{si}"
            sr = solve_subshard(sub, M, wo, t_sh, m_name, pmap, tmo, tag)
            sr["sub"] = si
            sres.append(sr)
        sts = [x["status"] for x in sres]
        overall = "sat" if "sat" in sts else ("unsat" if all(x == "unsat" for x in sts) else "unknown")
        rec = {
            "batch_id": f"close_stray_M{M}_wo{wo}_tsh{t_sh}_{m_name}_sh{sh_idx}",
            "M": M, "wo": wo, "t_sh": t_sh, "mode": m_name, "parent_shard": sh_idx,
            "n_sub": n_sub, "status": overall, "wall_sec": round(time.time() - t0, 2), "subs": sres,
        }
        flag = " *** SAT HIT! ***" if overall == "sat" else ""
        print(f"  STRAY M={M:2d} wo={wo} t_sh={t_sh} {m_name:17s} sh={sh_idx:2d} ({n_sub}w) -> {overall:7s} [{rec['wall_sec']:6.1f}s]{flag}", flush=True)
        with (EV / "coverage.jsonl").open("a", encoding="utf-8") as fp:
            fp.write(json.dumps({k: v for k, v in rec.items() if k != "subs"}) + "\n")
        out["stage2_stray_shards"].append(rec)
        OUT_JSON.write_text(json.dumps(out, indent=2), encoding="utf-8")

    print("\n=== STAGE 3: ZERO-EXTERIOR SINGLE-HALF EVEN PIN 0 AT n = 30..33 (m = 18..21) ===", flush=True)
    # ev_5 already 32/32 across n=26..33; ev_56 already 24/24 across n=26..31!
    SINGLE_MODES = [
        ("ev_29",    {29: 1}),
        ("ev_30_31", {30: 17, 31: 14}),
        ("ev_67",    {6: 1, 7: 4}),
        ("ev_29_30", {29: 1, 30: 17}),
        ("ev_29_31", {29: 1, 31: 14}),
        ("ev_57",    {5: 17, 7: 4}),
        ("ev_56",    {5: 17, 6: 1}),
    ]
    for n, m in [(30, 18), (31, 19), (32, 20), (33, 21)]:
        for m_name, pmap in SINGLE_MODES:
            if m_name == "ev_56" and n <= 31:
                continue  # Already 100% closed UNSAT!
            for t_sh in range(4):
                r = solve_job((n, 0, m, t_sh, m_name, pmap, 240000))
                gc.collect()
                out["stage3_zero_ext_single_half"].append(r)
                tag = " *** VERIFIED WITNESS! ***" if r["status"] == "sat" else ""
                print(f"  ZERO_EXT n={n} m={m} pin=0 {m_name:9s} t_sh={t_sh} -> {r['status']:7s} [{r['elapsed_sec']:6.2f}s]{tag}", flush=True)
                with (EV / "coverage.jsonl").open("a", encoding="utf-8") as fp:
                    fp.write(json.dumps(r) + "\n")
                OUT_JSON.write_text(json.dumps(out, indent=2), encoding="utf-8")

    print("\nSaved evidence/closed_stray_shards_and_zero_ext_n30_33.json!", flush=True)


if __name__ == "__main__":
    main()
