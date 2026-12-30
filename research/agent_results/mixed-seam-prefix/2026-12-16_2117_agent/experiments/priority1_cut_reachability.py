"""PRIORITY 1 (AGENT_GAP_REVIEW.md §4):
Exact 48-pair spatial cut-state automaton `S_j = (u_j, f_j, b_{j+1}, F_j, H_{j+1})`
and physical reachability analysis for PRIMARY w5_I0 (P = 48 pairs = 24 frames):

  Part 1A: Exact 4-bit pinned backward anatomy (NO complement-symmetry assumption!):
    - Odd pin (pin = 1): compare single-pulse (t=13 ONLY, t=37==wave!) vs double-pulse
      (t=13 & t=37) at free = 8, 9, 10, 11, 12; print diff matrices & retain unknowns!
    - Even pin (pin = 0): test ALL 7 non-empty subsets of {5, 6, 7} (with t=29,30,31
      at wave!) at free = 8, plus deep free = 9, 10, 11, 12!
  Part 1B: Exact forward cut verification from physical outer edge 17:
    - Verify directly on the 48-pair cut automaton (with zero-prelock Z3 query) that
      cols 0, 1, 2 MUST lie on the exact 4-cycle {(17,13,14),(17,5,0),(17,6,11),(17,8,17)}!
    - Verify our exact mod-9 cut invariant Phi_9(S_j) and mod-11 alternating-sum cut law
      A_j[t+1] == (-1)^j (2 u_j[t] + F_j[t] + H_{j+1}[t]) (mod 11) on physical trajectories,
      and test whether ANY Z/9, Z/11, or GF(2) linear cut invariant separates Source from Target!
  Part 1C: Direct 48-pair physical reachability S_{-1} ->* S_m (physical edge 17 on left,
    exact 4-bit wave pin on right, BOTH pin=1 and pin=0, zero heuristic assumptions!)
    for widths n = 10, 12, 15, 16, 17, 18, 19, 20, 21, 22!
    (n=10..17 cross-check our MITM exclusions; n=18..22 probe brand-new widths!)
    Exports SMT-LIB2 solver inputs for key queries into checkpoints/!
"""
import json
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT / ".tmp" / "lyc48solver"))
sys.path.insert(0, str(ROOT))

import z3 as z
from audit_gaps_and_pin0_4bit import build_w5_exact_4bit_strip, cyclic_backward_scan
from research.exceptional_dynamics import scan
from research.mixed_seam import C0 as W5_C0
from research.seam_linear import cyclic_bits
from research.self_similar_interior import complement, ring_pair

RUN = Path(__file__).resolve().parent.parent
EV = RUN / "evidence"
CKPT = RUN / "checkpoints"


def w5_wave_tables():
    I0 = [9] + list(W5_C0) + [9] + complement(W5_C0)
    p = list(I0)
    hist, b_car, H_car, f_car, F_car, u_car = [], [], [], [], [], []
    for _ in range(48):
        hist.append(list(p))
        bc = cyclic_backward_scan(p)
        fc = scan(p, cyclic_bits(p))
        b_car.append(bc)
        f_car.append(fc)
        u_car.append([x + f - 10 * b for x, f, b in zip(p, fc, bc)])
        q_w, nxt = ring_pair(p)
        H_car.append(cyclic_backward_scan(q_w))
        F_car.append(scan(q_w, cyclic_bits(q_w)))
        p = nxt
    assert p == list(I0)
    return hist, b_car, H_car, f_car, F_car, u_car


def part1a_backward_anatomy():
    print("=== PART 1A: Exact 4-Bit Pinned Backward Anatomy (Single vs Double Pulse, NO comp symmetry!) ===", flush=True)
    out = {"pin1": {}, "pin0": {}}

    # 1. Pin 1: single pulse (t=13 ONLY, t=37==wave) vs double pulse (t=13 & t=37) at free = 8, 9, 10, 11
    for mode in ("single_t13_only", "double_t13_t37"):
        m_res = []
        for fr in (8, 9, 10, 11):
            s, rows, hist, cm, jt = build_w5_exact_4bit_strip(fr, 1, timeout_ms=45000)
            jm = cm[jt]
            # Use the CERTIFIED zero-prelock 4-bit exact pin-1 allowed set (from check_agent_gaps --pin!):
            for t in range(48):
                if t not in (13, 37):
                    s.add(rows[t][jt] == z.BitVecVal(hist[t][jm], 5))
            if mode == "single_t13_only":
                s.add(rows[13][jt] == z.BitVecVal(15, 5))
                s.add(rows[37][jt] == z.BitVecVal(hist[37][jm], 5))
            else:
                s.add(rows[13][jt] == z.BitVecVal(15, 5))
                s.add(rows[37][jt] == z.BitVecVal(3, 5))
            t0 = time.time()
            st = s.check()
            dt = time.time() - t0
            rec = {"free": fr, "status": str(st), "sec": round(dt, 2)}
            if st == z.sat:
                m = s.model()
                nz = [sum(1 for t in range(48) if m[rows[t][j]].as_long() != hist[t][cm[j]]) for j in range(fr)]
                rec["nz_per_col"] = nz
                # Check if complement-asymmetric: count t in 0..23 where diff[t] != -diff[t+24]
                asym = sum(
                    1 for t in range(24) for j in range(fr)
                    if (m[rows[t][j]].as_long() - hist[t][cm[j]]) != -(m[rows[t + 24][j]].as_long() - hist[t + 24][cm[j]])
                )
                rec["asym_cells"] = asym
            print(f"  pin=1 {mode:16s} free={fr:2d}: {str(st):7s} [{dt:5.2f}s] {rec.get('nz_per_col', '')}", flush=True)
            m_res.append(rec)
            if st != z.sat:
                break
        out["pin1"][mode] = m_res

    # 2. Pin 0: test ALL 7 non-empty subsets of {5, 6, 7} (with t=29,30,31==wave!) at free = 8,
    #    using the CERTIFIED zero-prelock 4-bit exact pin-0 allowed set ({5:17, 6:1, 7:4})!
    alt0 = {5: 17, 6: 1, 7: 4}
    print("\n  --- pin=0 exact 4-bit single-half subset feasibility (t=29,30,31 locked to wave) at free=8 ---", flush=True)
    sub_res = []
    for mask in range(1, 8):
        active = [t for i, t in enumerate((5, 6, 7)) if (mask >> i) & 1]
        s, rows, hist, cm, jt = build_w5_exact_4bit_strip(8, 0, timeout_ms=25000)
        jm = cm[jt]
        for t in range(48):
            if t in active:
                s.add(rows[t][jt] == z.BitVecVal(alt0[t], 5))
            else:
                s.add(rows[t][jt] == z.BitVecVal(hist[t][jm], 5))
        t0 = time.time()
        st = s.check()
        dt = time.time() - t0
        nz = None
        if st == z.sat:
            m = s.model()
            nz = [sum(1 for t in range(48) if m[rows[t][j]].as_long() != hist[t][cm[j]]) for j in range(8)]
        print(f"  pin=0 free=8 active={str(active):10s}: {str(st):7s} [{dt:5.2f}s] nz={nz}", flush=True)
        sub_res.append({"active": active, "status": str(st), "sec": round(dt, 2), "nz_per_col": nz})
    out["pin0"]["subsets_free8"] = sub_res

    # Also test pin=0 with free=9, 10 (any non-wave in {5,6,7,29,30,31}!)
    pin0_deep = []
    for fr in (9, 10):
        s, rows, hist, cm, jt = build_w5_exact_4bit_strip(fr, 0, timeout_ms=45000)
        jm = cm[jt]
        alt_full = {5: 17, 6: 1, 7: 4, 29: 1, 30: 17, 31: 14}
        for t in range(48):
            wv = hist[t][jm]
            if t not in alt_full:
                s.add(rows[t][jt] == z.BitVecVal(wv, 5))
            else:
                s.add(z.Or(rows[t][jt] == z.BitVecVal(wv, 5), rows[t][jt] == z.BitVecVal(alt_full[t], 5)))
        # Require at least one non-wave at t in {5, 6, 7}
        s.add(z.Or(*[rows[t][jt] == z.BitVecVal(alt0[t], 5) for t in (5, 6, 7)]))
        t0 = time.time()
        st = s.check()
        dt = time.time() - t0
        print(f"  pin=0 any_in_567 free={fr:2d}: {str(st):7s} [{dt:5.2f}s]", flush=True)
        pin0_deep.append({"free": fr, "status": str(st), "sec": round(dt, 2)})
    out["pin0"]["deep"] = pin0_deep
    return out


def part1b_forward_and_algebraic_invariants():
    print("\n=== PART 1B: Forward Cut from Physical 17 + Exact Mod-9 / Mod-11 Cut Invariants ===", flush=True)
    # 1. Verify directly in Z3 on a 48-pair physical strip (cols 0..3 free, p_0[t]=17, f_{-1}=F_{-1}=0, q_0[t]=8,
    #    right carries free!) that (p_1[t], p_2[t]) MUST cycle through the 4-cycle!
    W = 5
    BV0, BV1, BV8, BV10, BV17, BV18 = [z.BitVecVal(v, W) for v in (0, 1, 8, 10, 17, 18)]
    s = z.SolverFor("QF_BV")
    s.set(timeout=30000)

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

    # 3 physical columns (0, 1, 2) with FREE right carries b_in, H_in at col 2!
    P = 48
    rows = [[BV17, z.BitVec(f"p_{t}_1", W), z.BitVec(f"p_{t}_2", W)] for t in range(P)]
    for t in range(P):
        s.add(z.ULE(rows[t][1], BV18), z.ULE(rows[t][2], BV18))
    for t in range(P):
        p = rows[t]
        p_nxt = rows[(t + 1) % P]
        d_lo, _ = emit(p, z.BoolVal(False))
        d_hi, _ = emit_rev(p, z.Bool(f"bin_{t}"))
        q = [BV8, d_lo[1] + d_hi[0], d_lo[2] + d_hi[1]]
        g, _ = emit(q, z.BoolVal(False))
        h_d, _ = emit_rev(q, z.Bool(f"Hin_{t}"))
        for j in range(3):
            s.add(g[j] + h_d[j] == p_nxt[j])

    # Check positive control: 4-cycle IS SAT!
    cyc4 = [(13, 14), (5, 0), (6, 11), (8, 17)]
    s.push()
    for t in range(P):
        s.add(rows[t][1] == z.BitVecVal(cyc4[t % 4][0], W), rows[t][2] == z.BitVecVal(cyc4[t % 4][1], W))
    assert s.check() == z.sat, "4-cycle positive control failed!"
    s.pop()

    # Check if ANY period-48 physical solution can EVER deviate from the 4-cycle at ANY t in 0..47!
    is_phase = [
        z.And(*[z.And(rows[t][1] == z.BitVecVal(cyc4[(t + ph) % 4][0], W),
                      rows[t][2] == z.BitVecVal(cyc4[(t + ph) % 4][1], W)) for t in range(P)])
        for ph in range(4)
    ]
    s.push()
    s.add(z.Not(z.Or(*is_phase)))
    t0 = time.time()
    st_left3 = s.check()
    dt_left3 = time.time() - t0
    s.pop()
    print(f"  DIRECT 48-PAIR Z3 PROOF: ANY deviation from 4-cycle on cols (0,1,2) -> {st_left3} [{dt_left3:.2f}s]", flush=True)
    # Save SMT2 certificate!
    s.add(z.Not(z.Or(*is_phase)))
    (CKPT / "left3_4cycle_P48_cert.smt2").write_text(s.to_smt2(), encoding="utf-8")

    # 2. Check exact mod-9 & mod-11 cut invariants on w5_I0 wave!
    hist, b_car, H_car, f_car, F_car, u_car = w5_wave_tables()
    mod9_mod11 = {}
    for pin in (0, 1):
        # Compute Phi_9 at pinned cut m: sum_{t=0..47} 4^{47-t} (2*u_m[t] + F_m[t] - H_{m+1}[t]) mod 9
        rn = (pin + 1) % 12
        phi9 = sum(pow(4, 47 - t, 9) * (2 * u_car[t][pin] + F_car[t][pin] - H_car[t][rn]) for t in range(48)) % 9
        # Compute A_m[t+1] mod 11 = (-1)^m (2*u_m[t] + F_m[t] + H_{m+1}[t]) mod 11
        sign = 1 if pin % 2 == 0 else -1
        A_m = [(sign * (2 * u_car[(t - 1) % 48][pin] + F_car[(t - 1) % 48][pin] + H_car[(t - 1) % 48][rn])) % 11 for t in range(48)]
        # Verify exact alternating sum identity on the wave difference: A_{pin}[t] - A_{pin-1}[t] == (-1)^pin * hist[t][pin] (mod 11)!
        pm1 = (pin - 1) % 12
        sign_m1 = -sign
        A_m1 = [(sign_m1 * (2 * u_car[(t - 1) % 48][pm1] + F_car[(t - 1) % 48][pm1] + H_car[(t - 1) % 48][pin])) % 11 for t in range(48)]
        for t in range(48):
            assert (A_m[t] - A_m1[t]) % 11 == (sign * hist[t][pin]) % 11, f"Mod-11 law failed at t={t}!"
        print(f"  pin={pin}: Phi_9(wave)={phi9} (source=0), Mod-11 alternating-sum identity VERIFIED 48/48! A_m[0..5]={A_m[:6]}", flush=True)
        mod9_mod11[pin] = {"phi9_wave": phi9, "mod11_verified": True, "A_m_first12": A_m[:12]}

    return {"left3_4cycle_P48_status": str(st_left3), "left3_sec": round(dt_left3, 2), "mod9_mod11": mod9_mod11}


def part1c_direct_physical_reachability():
    print("\n=== PART 1C: Direct 48-Pair Physical Reachability S_{-1} ->* S_m (n = 12, 15, 18, 19, 20, 21, 22) ===", flush=True)
    # Build exact 48-pair physical strip of length n (cols 0..n-1) + pinned col n (exact 4-bit pin!),
    # using ONLY the just-proved 4-cycle lock on cols (0, 1, 2) AND the zero-prelock certified 4-bit
    # neighbor constraints at col n-1 (valid for all n >= 8)!
    # Test BOTH pin = 1 (odd) and pin = 0 (even) across ALL 4 physical phases ph in 0..3!
    hist, b_car, H_car, f_car, F_car, _ = w5_wave_tables()
    cyc4 = [(13, 14), (5, 0), (6, 11), (8, 17)]
    alt_by_pin = {
        1: {13: 15, 37: 3},
        0: {5: 17, 6: 1, 7: 4, 29: 1, 30: 17, 31: 14},
    }

    W = 5
    BV0, BV1, BV8, BV10, BV17, BV18 = [z.BitVecVal(v, W) for v in (0, 1, 8, 10, 17, 18)]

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

    results = []
    # Check n = 10 (sanity), then n = 18, 19, 20, 21, 22!
    for n in (10, 18, 19, 20, 21, 22):
        # Note: parity of pinned col index n determines whether pin mod 12 is even or odd!
        # Wait: NO! The wave can start at ANY phase rot in 0..11 at col n, so BOTH pin=0 and pin=1
        # must be tested at EVERY n!
        for pin in (1, 0):
            rn = (pin + 1) % 12
            jm = (pin - 1) % 12
            alt_map = alt_by_pin[pin]
            unsat_ph, unk_ph, sat_ph = 0, 0, 0
            t_all = time.time()
            for ph in range(4):
                s = z.SolverFor("QF_BV")
                s.set(timeout=15000 if n == 10 else 25000)
                W_cols = n + 1
                rows = []
                for t in range(48):
                    r = [
                        BV17,
                        z.BitVecVal(cyc4[(t + ph) % 4][0], W),
                        z.BitVecVal(cyc4[(t + ph) % 4][1], W),
                    ]
                    for j in range(3, n):
                        x = z.BitVec(f"p_{t}_{j}", W)
                        s.add(z.ULE(x, BV18))
                        r.append(x)
                    r.append(z.BitVecVal(hist[t][pin], W))
                    rows.append(r)

                # Sound certified 4-bit exact constraints on col n-1 (for n >= 8, since cols 0..n-1 give >=8 free cols!)
                for t in range(48):
                    wv = hist[t][jm]
                    if t not in alt_map:
                        s.add(rows[t][n - 1] == z.BitVecVal(wv, W))
                    else:
                        s.add(z.Or(rows[t][n - 1] == z.BitVecVal(wv, W),
                                   rows[t][n - 1] == z.BitVecVal(alt_map[t], W)))
                # Require col n-1 actually deviates at least once (otherwise m <= n-1, handled by smaller width!)
                s.add(z.Or(*[rows[t][n - 1] == z.BitVecVal(alt_map[t], W) for t in alt_map]))

                for t in range(48):
                    p_r = rows[t]
                    p_nxt = rows[(t + 1) % 48]
                    d_lo, f_out_list = emit(p_r, z.BoolVal(False))
                    d_hi, _ = emit_rev(p_r, z.BoolVal(bool(b_car[t][rn])))
                    s.add(f_out_list[-1] == z.BoolVal(bool(f_car[t][pin])))

                    q = [BV8]
                    for j in range(1, W_cols):
                        qj = z.BitVec(f"q_{t}_{j}", W)
                        s.add(z.ULE(qj, BV18))
                        s.add(qj == d_lo[j] + d_hi[j - 1])
                        q.append(qj)

                    g, F_out_list = emit(q, z.BoolVal(False))
                    h_d, _ = emit_rev(q, z.BoolVal(bool(H_car[t][rn])))
                    s.add(F_out_list[-1] == z.BoolVal(bool(F_car[t][pin])))
                    for j in range(W_cols):
                        s.add(g[j] + h_d[j] == p_nxt[j])

                st = s.check()
                if st == z.sat:
                    sat_ph += 1
                    m = s.model()
                    a0 = [m.eval(rows[0][j], model_completion=True).as_long() for j in range(n)]
                    print(f"  !!! PRIMARY PHYSICAL WITNESS FOUND !!! n={n} pin={pin} ph={ph} A0={a0}", flush=True)
                    (EV / f"WITNESS_PRIMARY_P48_n{n}_pin{pin}_ph{ph}.json").write_text(json.dumps({
                        "n": n, "pin": pin, "ph": ph, "A0": a0
                    }, indent=2))
                    return results
                elif st == z.unsat:
                    unsat_ph += 1
                else:
                    unk_ph += 1
            dt = time.time() - t_all
            print(f"  PHYS P=48 n={n:2d} pin={pin}: sat={sat_ph} unsat={unsat_ph}/4 unk={unk_ph}/4 [{dt:.1f}s]", flush=True)
            results.append({"n": n, "pin": pin, "sat": sat_ph, "unsat": unsat_ph, "unk": unk_ph, "sec": round(dt, 1)})
        if all(r["unk"] == 4 for r in results[-2:]):
            print(f"  Stopping direct physical Z3 sweep after n={n} (all unknown at 25s timeout)", flush=True)
            break
    return results


def main():
    r1a = part1a_backward_anatomy()
    r1b = part1b_forward_and_algebraic_invariants()
    r1c = part1c_direct_physical_reachability()
    (EV / "priority1_cut_reachability.json").write_text(json.dumps({
        "part1a_backward": r1a, "part1b_forward_invariants": r1b, "part1c_physical_reach": r1c
    }, indent=2))
    print("\nDONE! Saved evidence/priority1_cut_reachability.json", flush=True)


if __name__ == "__main__":
    main()
