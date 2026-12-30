"""All-Width Local Strip Rigidity Test for Even Pin 0 Active Subsets {5}, {5,6}, {5,7}, {6,7} (and +24 translates)!
Motivation:
  In primary_T24_leftstrip_n26_33.py, even pin 0 {5} and {5,6} solved UNSAT in CONSTANT time
  (~25-31s) across m = 14, 15, and 16 — zero exponential growth in m!
  If a pure FREE-LEFT width-K strip (cols 0..K-1 left of pin_col=0, completely unrestricted left
  boundary carries ef_t, eF_t, edhi_t!) is UNSAT for some finite K, then THAT PROVES AN ALL-WIDTH
  (for ALL n >= 1!) MATHEMATICAL EXCLUSION of that even-pin-0 deviation profile for primary w5_I0 (b=1)!
Includes mandatory positive control: neither (all wave) MUST be SAT at the same K!
Saves SMT-LIB2 certificate for every proved all-width UNSAT theorem into checkpoints/!
"""
import json
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT / ".tmp" / "lyc48solver"))
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "research/agent_results/mixed-seam-prefix/2026-12-16_2117_agent/experiments"))

import z3 as z
from priority2_1104_intersect import wave_4bit_data
from research.mixed_seam import C0 as W5_C0
from research.self_similar_interior import complement

RUN = Path(__file__).resolve().parent.parent
EV = RUN / "evidence"
CKPT = RUN / "checkpoints"

TILE = [9] + list(W5_C0) + [9] + complement(W5_C0)
W = 5
BV0, BV1, BV9, BV10, BV18 = [z.BitVecVal(v, W) for v in (0, 1, 9, 10, 18)]


def emit_inline(row, lo_bool):
    c = lo_bool
    d_o, c_o = [], []
    for y in row:
        sv = y + z.If(c, BV1, BV0)
        f = z.UGE(sv, BV10)
        d_o.append(z.If(f, sv - BV10, sv))
        c_o.append(f)
        c = f
    return d_o, c_o


def emit_rev_inline(row, hi_bool):
    dr, cr = emit_inline(row[::-1], hi_bool)
    return dr[::-1], cr[::-1]


def test_free_left_strip(K, wo, pulse_map, timeout_ms=60000, save_smt_name=None):
    P = 48
    hist, b_car, H_car, f_car, F_car, _ = wave_4bit_data(TILE, P)
    s = z.SolverFor("QF_BV")
    s.set(timeout=timeout_ms)
    rows = [[z.BitVec(f"y_{t}_{j}", W) for j in range(K)] for t in range(P)]
    for t in range(P):
        for j in range(K):
            s.add(z.ULE(rows[t][j], BV18))
    jm = (wo - 1) % 12
    for t in range(P):
        s.add(rows[t][K - 1] == z.BitVecVal(pulse_map.get(t, hist[t][jm]), W))
    pin = [z.BitVecVal(hist[t][wo], W) for t in range(P)]
    rn = (wo + 1) % 12
    for t in range(P):
        ef = z.Bool(f"ef_{t}")
        eF = z.Bool(f"eF_{t}")
        edhi = z.BitVec(f"edhi_{t}", W)
        s.add(z.ULE(edhi, BV9))
        rf = rows[t] + [pin[t]]
        rnxt = rows[(t + 1) % P] + [pin[(t + 1) % P]]
        d_lo, f_out = emit_inline(rf, ef)
        d_hi, _ = emit_rev_inline(rf, z.BoolVal(bool(b_car[t][rn])))
        s.add(f_out[K] == z.BoolVal(bool(f_car[t][wo])))
        q = [d_lo[0] + edhi] + [d_lo[j] + d_hi[j - 1] for j in range(1, K + 1)]
        g, F_out = emit_inline(q, eF)
        hd, _ = emit_rev_inline(q, z.BoolVal(bool(H_car[t][rn])))
        s.add(F_out[K] == z.BoolVal(bool(F_car[t][wo])))
        for j in range(K + 1):
            s.add(g[j] + hd[j] == rnxt[j])
    t0 = time.time()
    st = s.check()
    dt = time.time() - t0
    if st == z.unsat and save_smt_name:
        (CKPT / save_smt_name).write_text(s.to_smt2(), encoding="utf-8")
    return str(st), round(dt, 2)


def main():
    # Mandatory positive control: neither (all wave) MUST be SAT at K=6!
    st_ctrl, dt_ctrl = test_free_left_strip(6, 0, {}, timeout_ms=30000)
    assert st_ctrl == "sat", f"Positive control failed: {st_ctrl}"
    print(f"POSITIVE CONTROL (wo=0 neither, free-left K=6): {st_ctrl} [{dt_ctrl}s]", flush=True)

    modes = [
        ("ev_5", {5: 17}),
        ("ev_56", {5: 17, 6: 1}),
        ("ev_57", {5: 17, 7: 4}),
        ("ev_67", {6: 1, 7: 4}),
        ("ev_29", {29: 1}),
        ("ev_29_30", {29: 1, 30: 17}),
        ("ev_29_31", {29: 1, 31: 14}),
        ("ev_30_31", {30: 17, 31: 14}),
    ]
    results = []
    for name, pmap in modes:
        row_res = {"mode": name, "wo": 0, "ks": {}}
        for K in (2, 3, 4, 5, 6, 7, 8):
            smt = f"allwidth_freeleft_wo0_{name}_K{K}.smt2"
            st, dt = test_free_left_strip(K, 0, pmap, timeout_ms=60000, save_smt_name=smt)
            row_res["ks"][str(K)] = {"status": st, "sec": dt}
            print(f"  wo=0 {name:10s} free-left K={K}: {st:7s} [{dt:6.2f}s]", flush=True)
            if st == "unsat":
                row_res["allwidth_proved_at_K"] = K
                row_res["cert_smt2"] = smt
                print(f"  *** ALL-WIDTH THEOREM PROVED: wo=0 {name} IMPOSSIBLE FOR ALL n >= 1 (free-left K={K} UNSAT -> {smt})! ***", flush=True)
                break
            if st == "unknown":
                break
        results.append(row_res)
        with (EV / "coverage.jsonl").open("a", encoding="utf-8") as fp:
            fp.write(json.dumps({"batch_id": f"freeleft_wo0_{name}", "family": "w5_I0", **row_res}) + "\n")
    (EV / "even_pin0_allwidth_rigidity.json").write_text(json.dumps(results, indent=2), encoding="utf-8")
    print("\nSaved evidence/even_pin0_allwidth_rigidity.json!", flush=True)


if __name__ == "__main__":
    main()
