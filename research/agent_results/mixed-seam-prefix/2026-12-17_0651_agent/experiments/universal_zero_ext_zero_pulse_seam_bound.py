"""40%/25% Bridge Theorem: UNIVERSAL ZERO-EXTERIOR, ZERO-PULSE, ZERO-COMPLEMENT SEAM-DEPTH LOWER BOUND!
Exact Mathematical Reduction:
  1. Verify exact time-space translation symmetry of w5_I0 (period 48, spatial period 12):
       hist[(t + 8) % 48][(c - 2) % 12] == hist[t][c]  (and IDENTICAL for all 4 carry bits f, F, b, H!)
     Because 8 == 0 (mod 4), shifting t -> (t + 8) % 48 preserves LEFT3_CYCLE[(t + t_sh) % 4] AND
     LeftCore[5] IDENTICALLY! Therefore, for ANY strip width m:
       - ALL 6 odd pins {1, 3, 5, 7, 9, 11} are 100% EXACTLY BIJECTIVE!
       - ALL 6 even pins {0, 2, 4, 6, 8, 10} are 100% EXACTLY BIJECTIVE!
  2. Therefore, proving just 8 Z3 queries (pin in {0, 1} x t_sh in {0, 1, 2, 3}) with pulse_map = None
     (ZERO pulse assumption! ZERO exterior assumption! ZERO complement assumption!) at width m PROVES:
       NO physical T^{24} (b=1) witness of ANY length n >= m + 1 can EVER have the exact 4-bit periodic
       w5_I0 wave starting at ANY column m_0 <= m!
     (Monotonicity: if the wave started at m_0 <= m, then col m itself would also be an exact 4-bit wave col!)
  3. Tests m = 13 (ALL 8/8 cases -> proves universal seam depth >= 14!), then m = 14 (ALL 8/8 cases, 240s cap ->
     aims to prove universal seam depth >= 15!), saving SMT-LIB2 certificates for EVERY solved UNSAT case!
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
from close_zero_ext_with_leftcore5 import (
    BV0, BV1, BV8, BV10, BV18, LEFT3_CYCLE, LEFT4_BY_STATE, LEFT5_BY_STATE, TILE, W,
    emit_inline, emit_rev_inline, verify_and_certify_hit, verify_leftcore5_on_all_48_halfsteps,
)
from priority2_1104_intersect import wave_4bit_data

RUN = Path(__file__).resolve().parent.parent
EV = RUN / "evidence"
CKPT = RUN / "checkpoints"
OUT_JSON = EV / "universal_zero_ext_zero_pulse_seam_bound.json"


def verify_translation_bijection():
    hist, b_car, H_car, f_car, F_car, _ = wave_4bit_data(TILE, 48)
    for t in range(48):
        for c in range(12):
            t2 = (t + 8) % 48
            c2 = (c - 2) % 12
            assert hist[t2][c2] == hist[t][c]
            assert b_car[t2][c2] == b_car[t][c]
            assert H_car[t2][c2] == H_car[t][c]
            assert f_car[t2][c2] == f_car[t][c]
            assert F_car[t2][c2] == F_car[t][c]
    print("VERIFIED: Exact 4-bit translation bijection (t+8 mod 48, c-2 mod 12) holds on ALL 48x12 cells (all odd pins isomorphic, all even pins isomorphic)!", flush=True)


def solve_unrestricted_leftstrip(m, pin_col, t_sh, timeout_ms=240000):
    P = 48
    L_w = 12
    hist, b_car, H_car, f_car, F_car, _ = wave_4bit_data(TILE, P)
    s = z.SolverFor("QF_BV")
    s.set(timeout=timeout_ms)
    rows = []
    for t in range(P):
        st = (t + t_sh) % 4
        c012 = LEFT3_CYCLE[st]
        row = [z.BitVecVal(c012[0], W), z.BitVecVal(c012[1], W), z.BitVecVal(c012[2], W)]
        for j in range(3, m):
            v = z.BitVec(f"y_{t}_{j}", W)
            s.add(z.ULE(v, BV18))
            row.append(v)
        row.append(z.BitVecVal(hist[t][pin_col], W))
        # Exact 100%-lossless Theorem A2 (LeftCore[5]) on cols 3, 4!
        s.add(z.Or(*[row[3] == z.BitVecVal(v, W) for v in LEFT4_BY_STATE[st]]))
        s.add(z.Or(*[z.And(row[3] == z.BitVecVal(v3, W), row[4] == z.BitVecVal(v4, W))
                     for (v3, v4) in LEFT5_BY_STATE[st]]))
        rows.append(row)

    rn = (pin_col + 1) % L_w
    for t in range(P):
        rf = rows[t]
        rnxt = rows[(t + 1) % P]
        d_lo, f_out = emit_inline(rf, z.BoolVal(False))
        d_hi, _ = emit_rev_inline(rf, z.BoolVal(bool(b_car[t][rn])))
        s.add(f_out[m] == z.BoolVal(bool(f_car[t][pin_col])))
        q = [BV8] + [d_lo[j] + d_hi[j - 1] for j in range(1, m + 1)]
        g, F_out = emit_inline(q, z.BoolVal(False))
        hd, _ = emit_rev_inline(q, z.BoolVal(bool(H_car[t][rn])))
        s.add(F_out[m] == z.BoolVal(bool(F_car[t][pin_col])))
        for j in range(m + 1):
            s.add(g[j] + hd[j] == rnxt[j])

    t0 = time.time()
    st = s.check()
    dt = time.time() - t0
    smt_name = None
    if st == z.unsat:
        smt_name = f"univ_zeroext_zeropulse_m{m}_pin{pin_col}_tsh{t_sh}.smt2"
        (CKPT / smt_name).write_text(s.to_smt2(), encoding="utf-8")
    rec = {
        "batch_id": f"univ_zeroext_zeropulse_m{m}_pin{pin_col}_tsh{t_sh}",
        "family": "w5_I0", "m": m, "pin_col": pin_col, "t_sh": t_sh,
        "exterior": "NONE (exact A0=17 + proved LeftCore[5])",
        "pulse_assumption": "NONE (all 2^48 profiles unrestricted!)",
        "status": str(st), "elapsed_sec": round(dt, 2), "smt2": smt_name,
    }
    if st == z.sat:
        mod = s.model()
        left_part = [mod.eval(rows[0][j], model_completion=True).as_long() for j in range(m + 1)]
        # Reconstruct minimal length-n witness with 12-pin_col wave tail:
        tail_len = (12 - (pin_col + 1)) % 12
        if tail_len == 0:
            tail_len = 12
        tail = [TILE[(pin_col + 1 + k) % 12] for k in range(tail_len)]
        pref = left_part + tail
        rec["prefix"] = pref
        rec["certification"] = verify_and_certify_hit(pref, f"univ_m{m}_pin{pin_col}_tsh{t_sh}")
    return rec


def main():
    verify_leftcore5_on_all_48_halfsteps()
    verify_translation_bijection()
    results = []
    # First prove m = 13 (ALL 8/8 cases -> universal seam depth >= 14!), then m = 14 (240s cap)!
    for m, tmo in [(13, 240000), (14, 240000)]:
        print(f"\n=== UNIVERSAL ZERO-EXTERIOR ZERO-PULSE SEAM BOUND AT m = {m} (pin=0,1 x t_sh=0..3) ===", flush=True)
        for pin_col in (1, 0):
            for t_sh in range(4):
                r = solve_unrestricted_leftstrip(m, pin_col, t_sh, timeout_ms=tmo)
                results.append(r)
                tag = " *** VERIFIED WITNESS! ***" if r["status"] == "sat" else ""
                print(f"  UNIV m={m} pin={pin_col} t_sh={t_sh} -> {r['status']:7s} [{r['elapsed_sec']:6.2f}s]{tag}", flush=True)
                with (EV / "coverage.jsonl").open("a", encoding="utf-8") as fp:
                    fp.write(json.dumps(r) + "\n")
                OUT_JSON.write_text(json.dumps(results, indent=2), encoding="utf-8")
    print("\nSaved evidence/universal_zero_ext_zero_pulse_seam_bound.json!", flush=True)


if __name__ == "__main__":
    main()
