"""20% Compute Allocation (§5.4): Exact Clock Derivation, Rigidity Classification & 1,144-State Bridge Audit
for ALL 6 Catalogued Width-6 (L=14) Waves + Short L6/L8/L12 Seam-Birth Waves!
Reads 2026-12-16_2117_agent/evidence/birth_waves_L6_14.json, derives exact ring period P_ret (in pairs)
under ring_pair (with exact spatial shift so tile repeats at the SAME column!), checks 4-bit zero-prelock
rigidity (with mandatory true_wave = SAT positive control!), and runs 1,144-state attached-exterior bridges
for non-rigid waves!
"""
import concurrent.futures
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
from priority2_1104_intersect import wave_4bit_data
from resolve_open_bridges_M7_and_L4 import build_bridge_solver
from research.self_similar_interior import ring_pair

RUN = Path(__file__).resolve().parent.parent
EV = RUN / "evidence"
CKPT = RUN / "checkpoints"
CACHE_PATH = CKPT / "attached_1144_states.json"
BIRTH_JSON = ROOT / "research/agent_results/mixed-seam-prefix/2026-12-16_2117_agent/evidence/birth_waves_L6_14.json"

W = 5
BV0, BV1, BV9, BV10, BV18 = [z.BitVecVal(v, W) for v in (0, 1, 9, 10, 18)]


def exact_column_period(tile):
    """Under ring_pair(row), each pair shifts the physical tile by 0 in ring_pair's coordinate convention
    (wait: check wave_4bit_data's exact fixed-column recurrence!). Compute exact fixed-column period P_col."""
    L = len(tile)
    # Use the EXACT fixed-column periodic step from wave_4bit_data!
    # Wait: in fixed exterior columns (where growth shifts right by +1/2 and stay shifts left by -1/2,
    # total 0 net shift per pair in exterior coordinates!), ring_pair shifts by 0 in growth+stay!
    # Verify on W5_I0 first!
    cur = list(tile)
    for t in range(1, 500):
        # 1 fixed-column pair on periodic ring of length L:
        # Growth: q[j] = d_lo[j] + d_hi[(j-1)%L], Stay: nxt[j] = g[j] + h[j]
        # Wait: let's match wave_4bit_data directly!
        # In ring_pair(p), u[j] = p[j]+f[j]-10*b[j], v[j] = p[j]+b[j]-10*f[j],
        # q[j] = u[(j-1)%L] + v[j] == d_lo[j] + d_hi[(j-1)%L]! So ring_pair IS the exact fixed-column pair!
        _, cur = ring_pair(cur)
        if cur == list(tile):
            return t
    return None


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


def check_4bit_rigidity_single_pin(tile, P, pin, free=6, timeout_ms=25000):
    """Exact 4-bit zero-prelock rigidity test at spatial pin `pin` with `free` columns to the left:
    1. Positive control: all free cols == wave -> MUST BE SAT!
    2. Disjunction: exists t in 0..P-1 with col (free-1) != hist[t][(pin-1)%L] -> UNSAT means rigid at this pin!"""
    L = len(tile)
    hist, b_car, H_car, f_car, F_car, _ = wave_4bit_data(tile, P)
    jm = (pin - 1) % L
    rn = (pin + 1) % L

    def make_solver():
        s = z.SolverFor("QF_BV")
        s.set(timeout=timeout_ms)
        rows = [[z.BitVec(f"y_{t}_{j}", W) for j in range(free)] for t in range(P)]
        for t in range(P):
            for j in range(free):
                s.add(z.ULE(rows[t][j], BV18))
        pin_col = [z.BitVecVal(hist[t][pin], W) for t in range(P)]
        for t in range(P):
            ef = z.Bool(f"ef_{t}")
            eF = z.Bool(f"eF_{t}")
            edhi = z.BitVec(f"edhi_{t}", W)
            s.add(z.ULE(edhi, BV9))
            rf = rows[t] + [pin_col[t]]
            rnxt = rows[(t + 1) % P] + [pin_col[(t + 1) % P]]
            d_lo, f_out = emit_inline(rf, ef)
            d_hi, _ = emit_rev_inline(rf, z.BoolVal(bool(b_car[t][rn])))
            s.add(f_out[free] == z.BoolVal(bool(f_car[t][pin])))
            q = [d_lo[0] + edhi] + [d_lo[j] + d_hi[j - 1] for j in range(1, free + 1)]
            g, F_out = emit_inline(q, eF)
            hd, _ = emit_rev_inline(q, z.BoolVal(bool(H_car[t][rn])))
            s.add(F_out[free] == z.BoolVal(bool(F_car[t][pin])))
            for j in range(free + 1):
                s.add(g[j] + hd[j] == rnxt[j])
        return s, rows

    # Positive control
    sc, rc = make_solver()
    for t in range(P):
        for j in range(free):
            sc.add(rc[t][j] == z.BitVecVal(hist[t][(pin - free + j) % L], W))
    assert sc.check() == z.sat, f"Positive control FAILED on pin={pin}!"

    # Zero-prelock deviation disjunction
    sd, rd = make_solver()
    sd.add(z.Or(*[rd[t][free - 1] != z.BitVecVal(hist[t][jm], W) for t in range(P)]))
    t0 = time.time()
    st = sd.check()
    dt = time.time() - t0
    return str(st), round(dt, 2), (sd.to_smt2() if st == z.unsat else None)


def main():
    birth_data = json.loads(BIRTH_JSON.read_text(encoding="utf-8"))
    by_name = {entry["name"]: entry for entry in birth_data}
    codes1144 = json.loads(CACHE_PATH.read_text(encoding="utf-8"))["codes32"]

    # Collect:
    #   1. ALL 6 width-6 (L=14) waves from L14_anti_w6!
    #   2. Both L6_sym birth waves (period 18)!
    #   3. Short L8_sym birth waves (period <= 48)!
    candidates = []
    for idx, orb in enumerate(by_name["L14_anti_w6_all"]["all_orbits"]):
        candidates.append((f"w6_L14_{idx}_p{orb['period']}", orb["rep"], orb["hasBirth"]))
    for idx, orb in enumerate(by_name["L12_anti_w5_all"]["birth_orbits"]):
        candidates.append((f"L12_birth_{idx}_p{orb['period']}", orb["rep"], True))
    for idx, orb in enumerate(by_name["L6_sym"]["birth_orbits"]):
        candidates.append((f"L6_birth_{idx}_p{orb['period']}", orb["rep"], True))
    for idx, orb in enumerate(by_name["L8_sym"]["birth_orbits"]):
        if orb["period"] <= 48:
            candidates.append((f"L8_birth_{idx}_p{orb['period']}", orb["rep"], True))

    print(f"Auditing {len(candidates)} catalogued w=6 and L6/L8 seam-birth waves...", flush=True)
    results = []
    for wname, rep, has_birth in candidates:
        P_col = exact_column_period(rep)
        print(f"\n=== {wname}: L={len(rep)}, P_col={P_col}, hasBirth={has_birth}, rep={rep} ===", flush=True)
        rec = {"name": wname, "L": len(rep), "P_col": P_col, "hasBirth": has_birth, "rep": rep}
        if P_col is None or P_col > 84:
            print(f"  Skipping Z3 strip/bridge (P_col={P_col} > 84)", flush=True)
            rec["status"] = "skipped_large_period"
            results.append(rec)
            continue

        # Step 1: Test 4-bit rigidity on pin=0 and pin=1 (quick free=4, then all pins if rigid!)
        pin_checks = {}
        any_sat = False
        all_unsat = True
        for pin in range(min(2, len(rep))):
            st, dt, smt = check_4bit_rigidity_single_pin(rep, P_col, pin, free=4, timeout_ms=25000)
            pin_checks[str(pin)] = {"status": st, "sec": dt, "free": 4}
            print(f"  4-bit rigidity pin={pin} free=4: {st} [{dt}s]", flush=True)
            if st == "sat":
                any_sat = True
                all_unsat = False
            elif st != "unsat":
                all_unsat = False

        if all_unsat:
            # Verify ALL remaining pins 2..L-1 to prove a BRAND-NEW CLASS-I ALL-WIDTH THEOREM!
            for pin in range(2, len(rep)):
                st, dt, smt = check_4bit_rigidity_single_pin(rep, P_col, pin, free=4, timeout_ms=25000)
                pin_checks[str(pin)] = {"status": st, "sec": dt, "free": 4}
                if st != "unsat":
                    all_unsat = False
                    if st == "sat":
                        any_sat = True
                    break
            if all_unsat:
                rec["classification"] = "CLASS_I_ALL_PINS_RIGID_UNSAT"
                _, _, smt0 = check_4bit_rigidity_single_pin(rep, P_col, 0, free=4, timeout_ms=25000)
                if smt0:
                    (CKPT / f"rigid_classI_{wname}_pin0.smt2").write_text(smt0, encoding="utf-8")
                print(f"  *** CLASS I RIGIDITY PROVED ACROSS ALL {len(rep)}/{len(rep)} PINS FOR {wname} (P_col={P_col})! ***", flush=True)
            else:
                rec["classification"] = "MIXED_OR_CLASS_II"
        else:
            rec["classification"] = "CLASS_II_NONRIGID" if any_sat else "UNKNOWN_RIGIDITY"

        rec["pin_checks"] = pin_checks

        # Step 2: If P_col <= 56 and divisible by 4 (compatible with period-4 exterior!) and NOT Class I rigid,
        # test 1,144-state attached-exterior bridges at M = 1, 2, 3!
        if rec["classification"] != "CLASS_I_ALL_PINS_RIGID_UNSAT" and P_col % 4 == 0 and P_col <= 56:
            bridge_res = []
            for M in (1, 2, 3):
                for wo in (0, 1):
                    for t_sh in range(4):
                        s, rows, _, full32 = build_bridge_solver(codes1144, rep, P_col, M, wo, t_sh, timeout_ms=30000)
                        t0 = time.time()
                        st = s.check()
                        dt = time.time() - t0
                        br = {"M": M, "wo": wo, "t_sh": t_sh, "status": str(st), "sec": round(dt, 2)}
                        if st == z.sat:
                            m = s.model()
                            br["code32"] = m.eval(full32, model_completion=True).as_long()
                            br["p0"] = [m.eval(rows[0][j], model_completion=True).as_long() for j in range(M)]
                            print(f"  *** BRIDGE SAT HIT {wname} M={M} wo={wo} t_sh={t_sh}: p0={br['p0']} ***", flush=True)
                            (EV / f"SAT_BRIDGE_{wname}_M{M}_wo{wo}_tsh{t_sh}.json").write_text(json.dumps(br, indent=2), encoding="utf-8")
                        bridge_res.append(br)
                n_u = sum(1 for b in bridge_res if b["M"] == M and b["status"] == "unsat")
                n_s = sum(1 for b in bridge_res if b["M"] == M and b["status"] == "sat")
                print(f"  1,144-state bridge M={M}: UNSAT={n_u}/8, SAT={n_s}/8", flush=True)
                if n_u < 8 and n_s == 0:
                    break
            rec["bridges_1144"] = bridge_res

        results.append(rec)
        with (EV / "coverage.jsonl").open("a", encoding="utf-8") as fp:
            fp.write(json.dumps({"batch_id": f"catalog_audit_{wname}", "family": wname, "P_col": P_col, "classification": rec.get("classification", rec.get("status"))}) + "\n")
        (EV / "catalog_w6_and_birth_waves_audit.json").write_text(json.dumps(results, indent=2), encoding="utf-8")

    print("\nSaved evidence/catalog_w6_and_birth_waves_audit.json!", flush=True)


if __name__ == "__main__":
    main()
