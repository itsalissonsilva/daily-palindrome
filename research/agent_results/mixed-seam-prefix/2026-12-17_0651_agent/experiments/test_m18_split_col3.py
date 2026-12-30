"""Universal Zero-Exterior, Zero-Pulse Seam-Depth Bound at m = 18 via Exact Disjoint col-3 Splitting!
Recall:
  - m = 13..17: ALL 40/40 UNSAT (0 unknowns, 40 SMT-LIB2 certs saved -> universal m_wave >= 18)!
  - Unsplit m = 18 hit 720s cap on t_sh=0.
  - By Theorem A2 (LeftCore[4]), at t = 0, rows[0][3] ONLY takes 5..7 exact values!
    (Specifically: t_sh=0 [17,13,14] -> {4,5,6,7,14} (5 vals!), t_sh=1 [17,5,0] -> 6 vals,
     t_sh=2 [17,6,11] -> 7 vals, t_sh=3 [17,8,17] -> 6 vals!)
  - Splitting m = 18 into exact disjoint sub-branches `rows[0][3] == v` (v in LEFT4_BY_STATE[t_sh])
    gives Z3 a fixed 4th column at t=0 and partitions the search tree cleanly!
  - Tests pin=0, t_sh=0 (5 branches x 300s cap) FIRST; if ALL 5 branches solve UNSAT, continues through
    ALL 8/8 cases of m = 18 -> proves universal m_wave >= 19!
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
from universal_zero_ext_zero_pulse_seam_bound import verify_translation_bijection

RUN = Path(__file__).resolve().parent.parent
EV = RUN / "evidence"
CKPT = RUN / "checkpoints"
OUT_JSON = EV / "universal_m18_col3_split.json"


def solve_m18_col3_branch(m, pin_col, t_sh, col3_val, timeout_ms=300000):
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
            if t == 0 and j == 3:
                row.append(z.BitVecVal(col3_val, W))
            else:
                v = z.BitVec(f"y_{t}_{j}", W)
                s.add(z.ULE(v, BV18))
                row.append(v)
        row.append(z.BitVecVal(hist[t][pin_col], W))
        if t == 0:
            c4_allowed = [v4 for (v3, v4) in LEFT5_BY_STATE[st] if v3 == col3_val]
            s.add(z.Or(*[row[4] == z.BitVecVal(v4, W) for v4 in c4_allowed]))
        else:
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
    rec = {"m": m, "pin_col": pin_col, "t_sh": t_sh, "col3_val": col3_val, "status": str(st), "sec": round(dt, 2)}
    if st == z.sat:
        mod = s.model()
        left_part = [mod.eval(rows[0][j], model_completion=True).as_long() for j in range(m + 1)]
        tail_len = (12 - (pin_col + 1)) % 12 or 12
        pref = left_part + [TILE[(pin_col + 1 + k) % 12] for k in range(tail_len)]
        rec["prefix"] = pref
        rec["certification"] = verify_and_certify_hit(pref, f"univ_m{m}_pin{pin_col}_tsh{t_sh}_c3_{col3_val}")
    return rec


def main():
    verify_leftcore5_on_all_48_halfsteps()
    verify_translation_bijection()
    results = []
    for pin_col in (0, 1):
        for t_sh in range(4):
            vals = LEFT4_BY_STATE[t_sh]
            print(f"\n=== UNIV m=18 pin={pin_col} t_sh={t_sh} (exact {len(vals)}-way col3 split: {vals}, 300s/branch) ===", flush=True)
            branches = []
            for v in vals:
                br = solve_m18_col3_branch(18, pin_col, t_sh, v, timeout_ms=300000)
                branches.append(br)
                tag = " *** VERIFIED WITNESS! ***" if br["status"] == "sat" else ""
                print(f"    c3={v:2d} -> {br['status']:7s} [{br['sec']:6.2f}s]{tag}", flush=True)
            sts = [b["status"] for b in branches]
            overall = "sat" if "sat" in sts else ("unsat" if all(x == "unsat" for x in sts) else "unknown")
            rec = {
                "batch_id": f"univ_m18_col3split_pin{pin_col}_tsh{t_sh}",
                "family": "w5_I0", "m": 18, "pin_col": pin_col, "t_sh": t_sh,
                "status": overall, "unsat_branches": sts.count("unsat"), "total_branches": len(vals),
                "branches": branches,
            }
            print(f"  => UNIV m=18 pin={pin_col} t_sh={t_sh} OVERALL: {overall} ({sts.count('unsat')}/{len(vals)} UNSAT)", flush=True)
            with (EV / "coverage.jsonl").open("a", encoding="utf-8") as fp:
                fp.write(json.dumps({k: v for k, v in rec.items() if k != "branches"}) + "\n")
            results.append(rec)
            OUT_JSON.write_text(json.dumps(results, indent=2), encoding="utf-8")


if __name__ == "__main__":
    main()
