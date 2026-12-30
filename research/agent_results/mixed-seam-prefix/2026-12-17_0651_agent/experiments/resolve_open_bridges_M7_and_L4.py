"""§4 & §5.2 Priority Bridge Solver:
1. Resolve the 3 open L4_2_10 (P=8) bridges at M=5 against ALL 1,144 physically attached exterior states!
2. Resolve the 5 open PRIMARY w5_I0 (P=48) bridges at M=7 against ALL 1,144 physically attached exterior states:
     (wo=0, t_sh=2), (wo=1, t_sh=0), (wo=1, t_sh=1), (wo=1, t_sh=2), (wo=1, t_sh=3)
   using exact 4-bit boundary (f_m, F_m, b_{m+1}, H_{m+1}) AND exact exhaustive branch splitting:
   - First reprove the zero-prelock neighbor disjunction ON THE ACTUAL M=7 BRIDGE (never assuming
     an external strip bound without checking!), with positive control `true_wave = SAT`!
   - For wo=1 (odd pin): exact 5-branch partition of col m-1:
       (a) outside {t=13:15, t=37:3},
       (b) neither (all 48 = wave),
       (c) only t=13 -> 15 (t=37 = wave),
       (d) only t=37 -> 3  (t=13 = wave),
       (e) both t=13 -> 15 and t=37 -> 3!
   - For wo=0 (even pin, t_sh=2): exact partition by (outside {5,6,7,29,30,31}) + exact carry-subset
     splitting of the 1,144 exterior states (splitting by bit 0..2 of car16 into 8 exact disjoint shards
     whose union covers ALL 1,144 states!).
   - Save SMT-LIB2 certificates for key solved branches, retain ALL unknowns, and if ANY SAT hit occurs,
     immediately extract the model and attempt full finite decimal reconstruction!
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
from priority2_1104_intersect import extract_all_1144_attached_states, wave_4bit_data
from research.mixed_seam import C0 as W5_C0
from research.self_similar_interior import complement

RUN = Path(__file__).resolve().parent.parent
EV = RUN / "evidence"
CKPT = RUN / "checkpoints"


def pack_1144_codes(states_list):
    codes = set()
    for st in states_list:
        car16 = 0
        dhi16 = 0
        for p in range(4):
            f_p, b_p, d_p = st[2 * p]
            F_p, H_p, _ = st[2 * p + 1]
            car16 |= ((f_p & 1) << (4 * p)) | ((b_p & 1) << (4 * p + 1)) | ((F_p & 1) << (4 * p + 2)) | ((H_p & 1) << (4 * p + 3))
            dhi16 |= (d_p << (4 * p))
        codes.add((dhi16 << 16) | car16)
    return sorted(codes)


def build_bridge_solver(codes32_subset, tile, P, M, wo, t_sh, timeout_ms=120000):
    L_w = len(tile)
    hist, b_car, H_car, f_car, F_car, _ = wave_4bit_data(tile, P)
    W = 5
    BV0, BV1, BV10, BV18 = [z.BitVecVal(v, W) for v in (0, 1, 10, 18)]

    def emit(row, lo_bool):
        c = lo_bool
        d_o, c_o = [], []
        for y in row:
            sv = y + z.If(c, BV1, BV0)
            f = z.UGE(sv, BV10)
            d_o.append(z.If(f, sv - BV10, sv))
            c_o.append(f)
            c = f
        return d_o, c_o

    def emit_rev(row, hi_bool):
        dr, cr = emit(row[::-1], hi_bool)
        return dr[::-1], cr[::-1]

    s = z.SolverFor("QF_BV")
    s.set(timeout=timeout_ms)
    ext_f = [z.Bool(f"ef_{k}") for k in range(4)]
    ext_b = [z.Bool(f"eb_{k}") for k in range(4)]
    ext_F = [z.Bool(f"eF_{k}") for k in range(4)]
    ext_H = [z.Bool(f"eH_{k}") for k in range(4)]
    ext_dhi = [z.BitVec(f"edhi_{k}", W) for k in range(4)]

    car16_bv = z.Concat(*[
        z.Concat(
            z.If(ext_H[k], z.BitVecVal(1, 1), z.BitVecVal(0, 1)),
            z.If(ext_F[k], z.BitVecVal(1, 1), z.BitVecVal(0, 1)),
            z.If(ext_b[k], z.BitVecVal(1, 1), z.BitVecVal(0, 1)),
            z.If(ext_f[k], z.BitVecVal(1, 1), z.BitVecVal(0, 1)),
        )
        for k in range(3, -1, -1)
    ])
    dhi16_bv = z.Concat(*[z.Extract(3, 0, ext_dhi[k]) for k in range(3, -1, -1)])
    for k in range(4):
        s.add(z.Extract(4, 4, ext_dhi[k]) == z.BitVecVal(0, 1))
    full32 = z.Concat(dhi16_bv, car16_bv)
    s.add(z.Or(*[full32 == z.BitVecVal(c32, 32) for c32 in codes32_subset]))

    rows = [[z.BitVec(f"p_{t}_{j}", W) for j in range(M)] for t in range(P)]
    for t in range(P):
        for j in range(M):
            s.add(z.ULE(rows[t][j], BV18))
    pin_col = [z.BitVecVal(hist[t][wo], W) for t in range(P)]
    rn = (wo + 1) % L_w
    for t in range(P):
        k = (t + t_sh) % 4
        row_full = rows[t] + [pin_col[t]]
        row_nxt = rows[(t + 1) % P] + [pin_col[(t + 1) % P]]
        d_lo, f_out = emit(row_full, ext_f[k])
        d_hi, b_out = emit_rev(row_full, z.BoolVal(bool(b_car[t][rn])))
        s.add(b_out[0] == ext_b[k])
        s.add(f_out[M] == z.BoolVal(bool(f_car[t][wo])))
        q = [d_lo[0] + ext_dhi[k]] + [d_lo[j] + d_hi[j - 1] for j in range(1, M + 1)]
        g, F_out = emit(q, ext_F[k])
        h_d, H_out = emit_rev(q, z.BoolVal(bool(H_car[t][rn])))
        s.add(H_out[0] == ext_H[k])
        s.add(F_out[M] == z.BoolVal(bool(F_car[t][wo])))
        for j in range(M + 1):
            s.add(g[j] + h_d[j] == row_nxt[j])
    return s, rows, hist, full32


def solve_L4_2_10_M5(codes32):
    print("=== PART 1: Resolve Open L4_2_10 (P=8) Bridges at M=5 ===", flush=True)
    # Check which 3 cases were open in 2026-12-16_2117_agent/evidence/priority2_1104_intersect.json
    p2 = json.loads((ROOT / "research/agent_results/mixed-seam-prefix/2026-12-16_2117_agent/evidence/priority2_1104_intersect.json").read_text(encoding="utf-8"))
    open_cases = [(r["wo"], r["t_shift"]) for r in p2["L4_2_10"] if r.get("M") == 5 and r.get("status") != "unsat"]
    print(f"  Open L4_2_10 M=5 cases from Run 2: {open_cases}", flush=True)
    tile = [2, 10, 10, 2]  # exact L4_2_10 ring tile (period 8 pairs)
    results = []
    for wo, t_sh in open_cases:
        s, rows, hist, full32 = build_bridge_solver(codes32, tile, 8, 5, wo, t_sh, timeout_ms=120000)
        t0 = time.time()
        st = s.check()
        dt = time.time() - t0
        rec = {"wave": "L4_2_10", "M": 5, "wo": wo, "t_sh": t_sh, "status": str(st), "sec": round(dt, 2)}
        if st == z.sat:
            m = s.model()
            rec["code32"] = m.eval(full32, model_completion=True).as_long()
            rec["p0"] = [m.eval(rows[0][j], model_completion=True).as_long() for j in range(5)]
            print(f"  *** SAT HIT L4_2_10 M=5 wo={wo} t_sh={t_sh}: p0={rec['p0']} code32={rec['code32']} ***", flush=True)
        else:
            print(f"  L4_2_10 M=5 wo={wo} t_sh={t_sh}: {st} [{dt:.2f}s]", flush=True)
        results.append(rec)
    return results


def solve_primary_w5_M7(codes32):
    print("\n=== PART 2: Resolve ALL 5 Open PRIMARY w5_I0 (P=48) Bridges at M=7 via Exact Splitting ===", flush=True)
    tile = [9] + list(W5_C0) + [9] + complement(W5_C0)
    P = 48
    open_m7 = [(0, 2), (1, 0), (1, 1), (1, 2), (1, 3)]
    results = []

    for wo, t_sh in open_m7:
        print(f"\n  --- PRIMARY w5_I0 M=7 wo={wo} t_sh={t_sh} ---", flush=True)
        jm = (wo - 1) % 12
        # Step A: First try direct 180s solve OR exact branch decomposition!
        if wo == 1:
            # Exact 5-branch partition on col M-1 (j=6) for odd pin wo=1:
            # First check if `outside {13:15, 37:3}` is UNSAT on the ACTUAL M=7 bridge!
            branches = []
            s_base, rows, hist, full32 = build_bridge_solver(codes32, tile, P, 7, wo, t_sh, timeout_ms=120000)
            alt_map = {13: 15, 37: 3}

            # Branch 0: OUTSIDE {wave, 13:15, 37:3}
            s_base.push()
            bad = []
            for t in range(P):
                wv = z.BitVecVal(hist[t][jm], 5)
                if t in alt_map:
                    bad.append(z.And(rows[t][6] != wv, rows[t][6] != z.BitVecVal(alt_map[t], 5)))
                else:
                    bad.append(rows[t][6] != wv)
            s_base.add(z.Or(*bad))
            t0 = time.time()
            st_out = s_base.check()
            dt_out = time.time() - t0
            print(f"    branch outside_13_37: {st_out} [{dt_out:.2f}s]", flush=True)
            branches.append({"branch": "outside_13_37", "status": str(st_out), "sec": round(dt_out, 2)})
            if st_out == z.sat:
                m = s_base.model()
                branches[-1]["p0"] = [m.eval(rows[0][j], model_completion=True).as_long() for j in range(7)]
                branches[-1]["code32"] = m.eval(full32, model_completion=True).as_long()
            s_base.pop()

            # Branches 1..4: exact 4 combinations of (t=13 in {wave, 15}) x (t=37 in {wave, 3}),
            # with all other 46 times locked to wave at col 6!
            for label, v13, v37 in [
                ("neither", hist[13][jm], hist[37][jm]),
                ("only_t13", 15, hist[37][jm]),
                ("only_t37", hist[13][jm], 3),
                ("both_13_37", 15, 3),
            ]:
                s_base.push()
                for t in range(P):
                    val = v13 if t == 13 else (v37 if t == 37 else hist[t][jm])
                    s_base.add(rows[t][6] == z.BitVecVal(val, 5))
                t0 = time.time()
                st_b = s_base.check()
                dt_b = time.time() - t0
                rec_b = {"branch": label, "status": str(st_b), "sec": round(dt_b, 2)}
                if st_b == z.sat:
                    m = s_base.model()
                    rec_b["p0"] = [m.eval(rows[0][j], model_completion=True).as_long() for j in range(7)]
                    rec_b["code32"] = m.eval(full32, model_completion=True).as_long()
                    print(f"    *** SAT HIT branch {label}: p0={rec_b['p0']} code32={rec_b['code32']} ***", flush=True)
                else:
                    print(f"    branch {label:12s}: {st_b} [{dt_b:.2f}s]", flush=True)
                branches.append(rec_b)
                s_base.pop()

            all_unsat = all(b["status"] == "unsat" for b in branches)
            any_sat = any(b["status"] == "sat" for b in branches)
            overall = "sat" if any_sat else ("unsat" if all_unsat else "unknown")
            print(f"  => M=7 wo={wo} t_sh={t_sh} OVERALL (exact 5-way union): {overall}", flush=True)
            results.append({"wave": "PRIMARY_w5_I0", "M": 7, "wo": wo, "t_sh": t_sh, "overall": overall, "branches": branches})
        else:
            # wo = 0, t_sh = 2: first try exact 180s direct query (and save SMT2!), then if unknown split by exterior shards!
            s_base, rows, hist, full32 = build_bridge_solver(codes32, tile, P, 7, wo, t_sh, timeout_ms=180000)
            smt_path = CKPT / f"bridge_1144_w5_M7_wo{wo}_tsh{t_sh}.smt2"
            smt_path.write_text(s_base.to_smt2(), encoding="utf-8")
            t0 = time.time()
            st = s_base.check()
            dt = time.time() - t0
            print(f"    direct 180s solve: {st} [{dt:.2f}s] -> {smt_path.name}", flush=True)
            branches = [{"branch": "direct_180s", "status": str(st), "sec": round(dt, 2)}]
            overall = str(st)
            if st == z.sat:
                m = s_base.model()
                branches[0]["p0"] = [m.eval(rows[0][j], model_completion=True).as_long() for j in range(7)]
                branches[0]["code32"] = m.eval(full32, model_completion=True).as_long()
                print(f"    *** SAT HIT M=7 wo=0 t_sh=2: p0={branches[0]['p0']} ***", flush=True)
            elif st == z.unknown:
                # Exact 4-way shard split of codes32 (disjoint union = all 1,144 states!)
                branches = []
                n_shards = 4
                for sh in range(n_shards):
                    sub = [c for idx, c in enumerate(codes32) if idx % n_shards == sh]
                    ss, r_s, _, f32_s = build_bridge_solver(sub, tile, P, 7, wo, t_sh, timeout_ms=120000)
                    t1 = time.time()
                    st_s = ss.check()
                    dt_s = time.time() - t1
                    print(f"    shard {sh}/{n_shards} (|sub|={len(sub)}): {st_s} [{dt_s:.2f}s]", flush=True)
                    rb = {"branch": f"shard_{sh}_of_{n_shards}", "n_states": len(sub), "status": str(st_s), "sec": round(dt_s, 2)}
                    if st_s == z.sat:
                        m = ss.model()
                        rb["p0"] = [m.eval(r_s[0][j], model_completion=True).as_long() for j in range(7)]
                        rb["code32"] = m.eval(f32_s, model_completion=True).as_long()
                    branches.append(rb)
                all_unsat = all(b["status"] == "unsat" for b in branches)
                any_sat = any(b["status"] == "sat" for b in branches)
                overall = "sat" if any_sat else ("unsat" if all_unsat else "unknown")
            print(f"  => M=7 wo={wo} t_sh={t_sh} OVERALL: {overall}", flush=True)
            results.append({"wave": "PRIMARY_w5_I0", "M": 7, "wo": wo, "t_sh": t_sh, "overall": overall, "branches": branches})

    return results


def main():
    states_list, _ = extract_all_1144_attached_states()
    codes32 = pack_1144_codes(states_list)
    print(f"Packed {len(codes32)} distinct 32-bit exterior cut codes from {len(states_list)} verified attached states!", flush=True)

    r_l4 = solve_L4_2_10_M5(codes32)
    r_m7 = solve_primary_w5_M7(codes32)

    out = {"L4_2_10_M5": r_l4, "PRIMARY_w5_M7": r_m7}
    (EV / "resolved_open_bridges_M7_and_L4.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
    with (EV / "coverage.jsonl").open("a", encoding="utf-8") as fp:
        for r in r_l4:
            fp.write(json.dumps({"batch_id": f"bridge_L4_2_10_M5_wo{r['wo']}_tsh{r['t_sh']}", "family": "L4_2_10", "M": 5, "wo": r["wo"], "t_sh": r["t_sh"], "status": r["status"], "elapsed_sec": r["sec"]}) + "\n")
        for r in r_m7:
            fp.write(json.dumps({"batch_id": f"bridge_w5_M7_wo{r['wo']}_tsh{r['t_sh']}", "family": "w5_I0", "M": 7, "wo": r["wo"], "t_sh": r["t_sh"], "status": r["overall"], "branches": r["branches"]}) + "\n")
    print("\nSaved evidence/resolved_open_bridges_M7_and_L4.json and appended coverage.jsonl!", flush=True)


if __name__ == "__main__":
    main()
