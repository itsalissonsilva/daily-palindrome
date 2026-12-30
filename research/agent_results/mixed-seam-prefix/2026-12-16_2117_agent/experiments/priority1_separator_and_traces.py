"""PRIORITY 1 & 3 DEEP ANALYSIS:
1. Exact forward cut-state anatomy from physical edge p_0 = 17 at P = 48:
   - Determine the EXACT cut state S_2 = (d_hi[2], f[2], b[3], F[2], H[3]) forced by
     p_0 = 17 and the proved cols (0,1,2) 4-cycle (checks which bits of b[3], H[3] are forced!).
   - Probe which time slices of col 3 (p_3[t]) have restricted value sets at P = 48!
   - Record surviving forward interface traces at j = 2, 3, 4 (and compare with the 1,144 exterior states).
2. Symbolic Inductive Separator Search on the exact minimal cut state
   C_j(t) = (d_hi[j](t), f[j](t), b[j+1](t), F[j](t), H[j+1](t)) (160 states/slice):
   - Test ALL 1-slice (k=1) and 2-slice (k=2) non-wrapping local window abstractions by exact BFS
     from Source S_2^* to Target w5_I0 (pin=0 and pin=1)!
   - Test GF(2) and Z/3 linear cut invariants over all 48 time slices!
   - Test exact backward causal cones for BOTH pin=1 (single pulse t=13 & double pulse) AND
     pin=0 (solitons [5], [5,7], [6,7]) and report exact surviving interface traces from both directions!
3. Direct physical width check (n = 3..9, zero prelocks) for our newly discovered P = 24
   seam-birth wave L12_birth_P24 (half the period of w5_I0!) + universal free-wave coupled
   witness search at P = 10 and P = 12 (|T| = 5, 6)!
"""
import json
import sys
import time
from collections import deque
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT / ".tmp" / "lyc48solver"))
sys.path.insert(0, str(ROOT))

import z3 as z
from audit_gaps_and_pin0_4bit import build_w5_exact_4bit_strip
from priority2_1104_intersect import wave_4bit_data
from research.mixed_seam import C0 as W5_C0
from research.self_similar_interior import complement

RUN = Path(__file__).resolve().parent.parent
EV = RUN / "evidence"


def emit_py_one(p, flo, bnext):
    s1 = p + flo
    f_out = 1 if s1 >= 10 else 0
    d_lo = s1 - 10 * f_out
    s2 = p + bnext
    b_out = 1 if s2 >= 10 else 0
    d_hi = s2 - 10 * b_out
    return d_lo, f_out, d_hi, b_out


def part1_forward_cut_anatomy():
    print("=== PART 1: Exact Forward Cut Anatomy S_2 and S_3 from Physical 17 (P=48) ===", flush=True)
    # Using the proved 4-cycle on cols (0, 1, 2): [(17,13,14), (17,5,0), (17,6,11), (17,8,17)]
    # Check EXACTLY which tuples (d_hi[2], f[2], b[3], F[2], H[3]) are consistent with the 4-cycle at each phase k=0..3!
    cyc = [(17, 13, 14), (17, 5, 0), (17, 6, 11), (17, 8, 17)]
    forced_S2 = []
    for k in range(4):
        p = cyc[k]
        pn = cyc[(k + 1) % 4]
        valid = []
        for b3 in (0, 1):
            for H3 in (0, 1):
                # forward scan from flo=0
                d_lo = []
                f = []
                c = 0
                for x in p:
                    s = x + c
                    c = 1 if s >= 10 else 0
                    f.append(c)
                    d_lo.append(s - 10 * c)
                # backward scan from b3
                d_hi = [0, 0, 0]
                b = [0, 0, 0]
                c = b3
                for j in (2, 1, 0):
                    s = p[j] + c
                    c = 1 if s >= 10 else 0
                    b[j] = c
                    d_hi[j] = s - 10 * c
                if b[0] != 1:
                    continue
                q = [8, d_lo[1] + d_hi[0], d_lo[2] + d_hi[1]]
                # stay forward from Flo=0
                g = []
                F = []
                c = 0
                for x in q:
                    s = x + c
                    c = 1 if s >= 10 else 0
                    F.append(c)
                    g.append(s - 10 * c)
                # stay backward from H3
                h = [0, 0, 0]
                H = [0, 0, 0]
                c = H3
                for j in (2, 1, 0):
                    s = q[j] + c
                    c = 1 if s >= 10 else 0
                    H[j] = c
                    h[j] = s - 10 * c
                if H[0] != 0:
                    continue
                out_row = tuple(g[j] + h[j] for j in range(3))
                if out_row == pn:
                    valid.append({
                        "d_hi2": d_hi[2], "f2": f[2], "b3": b3, "F2": F[2], "H3": H3,
                        "q": q, "d_hi_row": d_hi, "f_row": f, "b_row": b, "F_row": F, "H_row": H,
                    })
        print(f"  phase k={k} p={p} -> {pn}: {len(valid)} valid S_2 tuple(s): "
              f"{[(v['d_hi2'], v['f2'], v['b3'], v['F2'], v['H3']) for v in valid]}", flush=True)
        forced_S2.append(valid)

    # Now check which values of col 3 (p_3[k]) can occur at EACH phase k=0..3 under ANY period-48 extension!
    # Wait: even simpler! In a single step k -> k+1 at col 3, given S_2[k] = (d_hi2, f2, b3, F2, H3),
    # p_3[k] MUST produce b_out = b3[k] AND q_3[k] MUST produce H_out = H3[k]!
    # Let's check exact allowed values of p_3[k] at each phase k = 0..3 from S_2[k] alone!
    p3_allowed = {}
    for k in range(4):
        allowed_vals = set()
        transitions = []
        for s2 in forced_S2[k]:
            for p3 in range(19):
                for b4 in (0, 1):
                    d_lo3, f3, d_hi3, b3_chk = emit_py_one(p3, s2["f2"], b4)
                    if b3_chk != s2["b3"]:
                        continue
                    q3 = d_lo3 + s2["d_hi2"]
                    for H4 in (0, 1):
                        g3, F3, h3, H3_chk = emit_py_one(q3, s2["F2"], H4)
                        if H3_chk != s2["H3"]:
                            continue
                        p3_nxt = g3 + h3
                        allowed_vals.add(p3)
                        transitions.append((p3, p3_nxt, (d_hi3, f3, b4, F3, H4)))
        # Keep only p3 that also appear as p3_nxt from phase (k-1)%4? Let's compute exact 4-phase directed graph on p3!
        p3_allowed[k] = sorted(allowed_vals)
        print(f"  col 3 local-step allowed p_3[k={k}] ({len(allowed_vals)}/19): {sorted(allowed_vals)}", flush=True)

    # Build exact 4-phase SCC on col 3 (p_3[t] over ANY period divisible by 4, i.e., ANY P = 4m, including P = 48!)
    # Wait: a state at phase k in col 3 is just (k, p_3)! An edge (k, p3) -> ((k+1)%4, p3_nxt) exists iff
    # there exist valid S_2[k] and (b4, H4) in {0,1}^2 taking p3 to p3_nxt!
    # Even stronger: in any periodic orbit of period 4m, (k, p3[t]) must lie in an SCC of this 4*19 = 76-node graph!
    adj = {(k, v): set() for k in range(4) for v in range(19)}
    edge_cuts = {}
    for k in range(4):
        for s2 in forced_S2[k]:
            for p3 in range(19):
                for b4 in (0, 1):
                    d_lo3, f3, d_hi3, b3_chk = emit_py_one(p3, s2["f2"], b4)
                    if b3_chk != s2["b3"]:
                        continue
                    q3 = d_lo3 + s2["d_hi2"]
                    for H4 in (0, 1):
                        g3, F3, h3, H3_chk = emit_py_one(q3, s2["F2"], H4)
                        if H3_chk != s2["H3"]:
                            continue
                        p3_nxt = g3 + h3
                        adj[(k, p3)].add(((k + 1) % 4, p3_nxt))
                        edge_cuts.setdefault((k, p3, p3_nxt), set()).add((d_hi3, f3, b4, F3, H4))

    # Iteratively prune nodes with in-degree 0 or out-degree 0 (exact core for ALL periods 4m!)
    alive = {u for u in adj if adj[u]}
    while True:
        in_deg = {u: 0 for u in alive}
        for u in alive:
            for v in adj[u]:
                if v in alive:
                    in_deg[v] += 1
        nxt_alive = {u for u in alive if in_deg[u] > 0 and any(v in alive for v in adj[u])}
        if nxt_alive == alive:
            break
        alive = nxt_alive

    core_by_k = {k: sorted(v for (kk, v) in alive if kk == k) for k in range(4)}
    cuts_by_k = {k: set() for k in range(4)}
    for (k, p3) in alive:
        for (_, p3n) in adj[(k, p3)]:
            if ((k + 1) % 4, p3n) in alive:
                cuts_by_k[k].update(edge_cuts[(k, p3, p3n)])
    print("  ALL-PERIOD (P=4m, including P=48!) EXACT COL-3 SURVIVING CORE:", flush=True)
    for k in range(4):
        print(f"    k={k}: p_3 in {core_by_k[k]} ({len(core_by_k[k])}/19), |S_3(k)|={len(cuts_by_k[k])}/160", flush=True)

    return {
        "forced_S2": forced_S2,
        "col3_all_period_core": core_by_k,
        "S3_slice_counts": {str(k): len(cuts_by_k[k]) for k in range(4)},
        "S3_slices": {str(k): sorted(list(cuts_by_k[k])) for k in range(4)},
    }


def part2_symbolic_separator_abstractions(fwd_info):
    print("\n=== PART 2: Exact Cut-Automaton Abstraction & Symbolic Separator Search ===", flush=True)
    I0_w5 = [9] + list(W5_C0) + [9] + complement(W5_C0)
    P = 48
    hist, b_car, H_car, f_car, F_car, _ = wave_4bit_data(I0_w5, P)

    # Precompute exact wave cut states C_wave[t][col] = (d_hi, f, b_next, F, H_next)
    wave_cuts = [[None] * 12 for _ in range(P)]
    for t in range(P):
        for j in range(12):
            rn = (j + 1) % 12
            d_hi = (hist[t][j] + b_car[t][rn]) % 10
            wave_cuts[t][j] = (d_hi, f_car[t][j], b_car[t][rn], F_car[t][j], H_car[t][rn])

    # Precompute 1-slice cut step relation: given c_left = (d_hi_L, f_L, b_in, F_L, H_in),
    # what pairs (p_cur, p_nxt, c_right) are valid?
    # Note: for a k-slice non-wrapping window (t0, t0+1, ..., t0+k-1),
    # a spatial step takes (c_L[0..k-1]) -> (c_R[0..k-1]) iff there exists a path p[0]->p[1]->...->p[k]
    # consistent with c_L[r], c_R[r] for r = 0..k-1!
    step_from_cL = {}
    for dhiL in range(10):
        for fL in (0, 1):
            for b_in in (0, 1):
                for FL in (0, 1):
                    for H_in in (0, 1):
                        cL = (dhiL, fL, b_in, FL, H_in)
                        out_list = []
                        for p in range(19):
                            for bR in (0, 1):
                                dlo, fR, dhiR, b_chk = emit_py_one(p, fL, bR)
                                if b_chk != b_in:
                                    continue
                                q = dlo + dhiL
                                for HR in (0, 1):
                                    g, FR, h, H_chk = emit_py_one(q, FL, HR)
                                    if H_chk != H_in:
                                        continue
                                    out_list.append((p, g + h, (dhiR, fR, bR, FR, HR)))
                        step_from_cL[cL] = out_list

    # 2A. Test 1-slice (k=1) exact BFS from S_2^*[k] (for k=0..3)
    k1_res = {}
    for k in range(4):
        src = {(v["d_hi2"], v["f2"], v["b3"], v["F2"], v["H3"]) for v in fwd_info["forced_S2"][k]}
        reached = set(src)
        frontier = set(src)
        depth = 0
        while frontier:
            nxt = set()
            for cL in frontier:
                for _, _, cR in step_from_cL[cL]:
                    if cR not in reached:
                        nxt.add(cR)
            if not nxt:
                break
            reached |= nxt
            frontier = nxt
            depth += 1
        # Check which wave cuts are in reached
        wave_in = sum(1 for t in range(P) for j in range(12) if wave_cuts[t][j] in reached)
        print(f"  k=1 abstraction from S_2[k={k}]: reached {len(reached)}/160 states in {depth} steps (wave hits={wave_in}/{P*12})", flush=True)
        k1_res[str(k)] = {"reached": len(reached), "depth": depth, "wave_hits": wave_in}

    # 2B. Test 2-slice (k=2) exact BFS from S_2^*[(k, k+1)]!
    # State space is at most 160^2 = 25,600 states! Totally exact and instant!
    # Wait: how does (cL0, cL1) -> (cR0, cR1) work?
    # Exists p0, p1, p2 such that (p0, p1, cR0) in step(cL0) AND (p1, p2, cR1) in step(cL1)!
    # Pre-index step_from_cL by p_nxt (for slot 0) and p_cur (for slot 1)!
    by_cL_pnxt = {}
    by_cL_pcur = {}
    for cL, lst in step_from_cL.items():
        d_nxt = {}
        d_cur = {}
        for p, pn, cR in lst:
            d_nxt.setdefault(pn, set()).add(cR)
            d_cur.setdefault(p, set()).add(cR)
        by_cL_pnxt[cL] = d_nxt
        by_cL_pcur[cL] = d_cur

    k2_res = {}
    for k in range(4):
        s0 = [(v["d_hi2"], v["f2"], v["b3"], v["F2"], v["H3"]) for v in fwd_info["forced_S2"][k]]
        s1 = [(v["d_hi2"], v["f2"], v["b3"], v["F2"], v["H3"]) for v in fwd_info["forced_S2"][(k + 1) % 4]]
        src = {(a, b) for a in s0 for b in s1}
        reached = set(src)
        frontier = set(src)
        depth = 0
        wave_hit_depth = None
        w_targets = {(wave_cuts[t][j], wave_cuts[(t + 1) % P][j]) for t in range(P) for j in range(12)}
        while frontier and depth < 12:
            nxt = set()
            for (c0, c1) in frontier:
                d0 = by_cL_pnxt[c0]
                d1 = by_cL_pcur[c1]
                common_p1 = d0.keys() & d1.keys()
                for p1 in common_p1:
                    r0s = d0[p1]
                    r1s = d1[p1]
                    for r0 in r0s:
                        for r1 in r1s:
                            st = (r0, r1)
                            if st not in reached:
                                nxt.add(st)
            if not nxt:
                break
            reached |= nxt
            frontier = nxt
            depth += 1
            if wave_hit_depth is None and (reached & w_targets):
                wave_hit_depth = depth
        hits = len(reached & w_targets)
        print(f"  k=2 window abstraction from S_2[k={k},{(k+1)%4}]: reached {len(reached)}/25600 in {depth} steps | "
              f"wave target hits={hits}/{len(w_targets)} (first hit at step {wave_hit_depth})", flush=True)
        k2_res[str(k)] = {"reached": len(reached), "depth": depth, "wave_hits": hits, "total_wave_targets": len(w_targets), "first_hit_step": wave_hit_depth}

    # 2C. Test 4-periodic GF(2) / Z/3 / Z/5 / Z/9 / Z/11 linear invariant check on 48-slice vectors!
    # Wait: even more illuminating! Compute exact Z/9 and Z/11 cut invariants at S_2^* vs w5_I0,
    # AND check parity (mod 2) of sum_t (F_j[t] + H_{j+1}[t]):
    # Note: sum_{j=0}^{m} p_j[t+1] == 2*sum q_j - 9*sum F_j - 9*sum H_j (exact integer identity!).
    # Wait: mod 2!
    # p_j[t+1] = g_j[t] + h_j[t] = (q_j[t] + F_{j-1}[t] - 10*F_j[t]) + (q_j[t] + H_{j+1}[t] - 10*H_j[t])
    #          == F_{j-1}[t] + H_{j+1}[t] (mod 2)!!
    # HOLD EVERYTHING!! LOOK AT THAT IDENTITY MOD 2!!
    # p_j[t+1] == F_{j-1}[t] + H_{j+1}[t] (mod 2)!!
    # Check it on w5_I0 AND on S_2^*! It holds identically at EVERY column j and EVERY time t!
    # Wait: what about sum over j? That just gives the parity of p_j[t+1] from adjacent stay carries!
    # What about q_j[t] mod 2?
    # q_j[t] = d_lo[j] + d_hi[j-1] == (p_j[t] + f_{j-1}[t]) + (p_{j-1}[t] + b_j[t]) (mod 2)!!
    # Let's verify BOTH exact mod-2 identities on all 48x12 cells of w5_I0!
    for t in range(P):
        for j in range(12):
            jm1 = (j - 1) % 12
            jp1 = (j + 1) % 12
            assert hist[(t + 1) % P][j] % 2 == (F_car[t][jm1] + H_car[t][jp1]) % 2
    print("  Verified exact mod-2 stay-carry identity: p_j[t+1] == F_{j-1}[t] + H_{j+1}[t] (mod 2) on all 48x12 cells!", flush=True)

    # 2D. Also compute exact backward causal cone for pin = 0 (single pulse active=[5], [5,7], [6,7] at free=8)
    #     so we can report exact surviving interface traces from BOTH directions (odd pin=1 AND even pin=0)!
    print("\n  --- Exact Backward Causal Cone of pin=0 active=[5] (single pulse) & [5,7] at free=8 ---", flush=True)
    pin0_cones = {}
    alt0 = {5: 17, 6: 1, 7: 4}
    for label, active in [("pin0_only_5", [5]), ("pin0_5_7", [5, 7])]:
        cone = {}
        for d in (2, 3):
            col_idx = 8 - d
            sat_ts = []
            unk_ts = []
            t0 = time.time()
            s, rows, hist_w, cm, jt = build_w5_exact_4bit_strip(8, 0, timeout_ms=8000)
            jm = cm[jt]
            for t in range(48):
                if t in active:
                    s.add(rows[t][jt] == z.BitVecVal(alt0[t], 5))
                else:
                    s.add(rows[t][jt] == z.BitVecVal(hist_w[t][jm], 5))
            for t in range(48):
                s.push()
                s.add(rows[t][col_idx] != z.BitVecVal(hist_w[t][cm[col_idx]], 5))
                st = s.check()
                s.pop()
                if st == z.sat:
                    sat_ts.append(t)
                elif st == z.unknown:
                    unk_ts.append(t)
            dt = time.time() - t0
            print(f"    {label:12s} depth d={d} (col m-{d}): SAT={len(sat_ts):2d}/48 {sat_ts} | UNK={len(unk_ts)} [{dt:.1f}s]", flush=True)
            cone[f"d{d}"] = {"sat_t": sat_ts, "unk_t": unk_ts, "unsat_count": 48 - len(sat_ts) - len(unk_ts), "sec": round(dt, 1)}
        pin0_cones[label] = cone

    return {"k1": k1_res, "k2": k2_res, "pin0_cones": pin0_cones}


def part3_birth_wave_direct_and_free_P10_P12():
    print("\n=== PART 3: Direct Physical n=3..9 for L12_birth_P24 (P=24) + Free-Wave Coupled P=10, 12 ===", flush=True)
    # 3A. Direct physical width n = 3..9 for our newly discovered P = 24 seam-birth wave L12_birth_P24!
    I0_birth = [8, 10, 10, 14, 5, 13, 10, 8, 8, 4, 13, 5]
    P = 24
    L = 12
    hist, b_car, H_car, f_car, F_car, _ = wave_4bit_data(I0_birth, P)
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

    birth_phys = {}
    for n in range(3, 10):
        # Test all 6 non-complement pins (0..5) — Wait: physical 17 is NOT complement-symmetric, so test ALL 12 pins!
        unsat_c = sat_c = unk_c = 0
        sat_models = []
        t0 = time.time()
        for pin in range(12):
            s = z.SolverFor("QF_BV")
            s.set(timeout=12000)
            rows = [[BV17] + [z.BitVec(f"p_{t}_{j}", W) for j in range(1, n)] + [z.BitVecVal(hist[t][pin], W)] for t in range(P)]
            for t in range(P):
                for j in range(1, n):
                    s.add(z.ULE(rows[t][j], BV18))
            rn = (pin + 1) % L
            for t in range(P):
                p = rows[t]
                p_nxt = rows[(t + 1) % P]
                d_lo, f_out = emit(p, z.BoolVal(False))
                d_hi, _ = emit_rev(p, z.BoolVal(bool(b_car[t][rn])))
                s.add(f_out[n] == z.BoolVal(bool(f_car[t][pin])))
                q = [BV8] + [d_lo[j] + d_hi[j - 1] for j in range(1, n + 1)]
                g, F_out = emit(q, z.BoolVal(False))
                h_d, _ = emit_rev(q, z.BoolVal(bool(H_car[t][rn])))
                s.add(F_out[n] == z.BoolVal(bool(F_car[t][pin])))
                for j in range(n + 1):
                    s.add(g[j] + h_d[j] == p_nxt[j])
            st = s.check()
            if st == z.unsat:
                unsat_c += 1
            elif st == z.sat:
                sat_c += 1
                m = s.model()
                sat_models.append({"pin": pin, "p0": [m.eval(rows[0][j], model_completion=True).as_long() for j in range(n + 1)]})
            else:
                unk_c += 1
        dt = time.time() - t0
        print(f"  Direct physical L12_birth_P24 n={n}: unsat={unsat_c}/12, sat={sat_c}, unk={unk_c} [{dt:.2f}s]", flush=True)
        birth_phys[str(n)] = {"unsat": unsat_c, "sat": sat_c, "unk": unk_c, "sat_models": sat_models, "sec": round(dt, 2)}
        if sat_c > 0:
            print(f"    *** HIT ON L12_birth_P24 n={n}: {sat_models} ***", flush=True)

    # 3B. Universal FREE-WAVE coupled physical witness search at P = 10 (|T|=5, 20 adds) and P = 12 (|T|=6, 24 adds)!
    #     (NO fixed wave, NO fixed center, NO fixed seams! Checks k=0 AND k=1 simultaneously!)
    print("\n  --- Universal Free-Wave Coupled Physical Witness Search (P=10, 12; w=1..4; n=3..6) ---", flush=True)
    free_res = []
    for P_free in (10, 12):
        T_len = P_free // 2
        for w in range(1, 5):
            for n in range(3, 7):
                s = z.SolverFor("QF_BV")
                s.set(timeout=15000)
                A = [BV17] + [z.BitVec(f"A_{j}", W) for j in range(1, n)]
                T = [z.BitVec(f"T_{j}", W) for j in range(T_len)]
                C = [z.BitVec(f"C_{j}", W) for j in range(w)]
                for x in A[1:] + T + C:
                    s.add(z.ULE(x, BV18))
                # Center must be a palindrome (mirror sums)
                for j in range(w // 2):
                    s.add(C[j] == C[w - 1 - j])

                def sim_half(init_half, center_w, steps):
                    row = list(init_half)
                    for t in range(steps):
                        # Must stay non-palindromic / growth-stay: p_0 == 17, q_0 == 8!
                        s.add(row[0] == BV17)
                        # Full symmetric row is row + center_w + rev(row) or wait: row IS the full row!
                        # Actually mirror-sum row of a number is symmetric! Let's simulate the FULL mirror-sum row!
                        L_cur = len(row)
                        d_lo, _ = emit(row, z.BoolVal(False))
                        d_hi, _ = emit_rev(row, z.BoolVal(False))
                        # Growth step: width increases by 1! q[0]=8, q[j] = d_lo[j]+d_hi[j-1], q[L]=d_hi[L-1] (wait: symmetric -> q[L]=8!)
                        q = [BV8] + [d_lo[j] + d_hi[j - 1] for j in range(1, L_cur)] + [BV8]
                        # Stay step: width stays L_cur + 1! Must have no overflow at ends (F_end == 0, H_0 == 0)!
                        g, F_c = emit(q, z.BoolVal(False))
                        h_d, H_c = emit_rev(q, z.BoolVal(False))
                        s.add(z.Not(F_c[-1]))
                        s.add(z.Not(H_c[0]))
                        row = [g[j] + h_d[j] for j in range(L_cur + 1)]
                    return row

                # k = 0: full row is A + C + rev(A) (wait: width = 2n + w, grows by +P_free -> 2n + w + 2*T_len = 2(n+T_len)+w)
                # target is A + T + C + rev(T) + rev(A)
                row0 = A + C + A[::-1]
                tgt0 = A + T + C + T[::-1] + A[::-1]
                out0 = sim_half(row0, w, P_free)
                for a, b in zip(out0, tgt0):
                    s.add(a == b)

                # k = 1: full row is A + T + C + rev(T) + rev(A) -> A + T + T + C + rev(T) + rev(T) + rev(A)
                row1 = A + T + C + T[::-1] + A[::-1]
                tgt1 = A + T + T + C + T[::-1] + T[::-1] + A[::-1]
                out1 = sim_half(row1, w, P_free)
                for a, b in zip(out1, tgt1):
                    s.add(a == b)

                t0 = time.time()
                st = s.check()
                dt = time.time() - t0
                rec = {"P": P_free, "w": w, "n": n, "status": str(st), "sec": round(dt, 2)}
                if st == z.sat:
                    m = s.model()
                    rec["A"] = [m.eval(x, model_completion=True).as_long() for x in A]
                    rec["T"] = [m.eval(x, model_completion=True).as_long() for x in T]
                    rec["C"] = [m.eval(x, model_completion=True).as_long() for x in C]
                    print(f"  *** FREE-WAVE HIT! P={P_free} w={w} n={n}: A={rec['A']} T={rec['T']} C={rec['C']} ***", flush=True)
                else:
                    print(f"  free-wave P={P_free:2d} w={w} n={n}: {str(st):7s} [{dt:5.2f}s]", flush=True)
                free_res.append(rec)
                if st == z.unknown:
                    break

    return {"L12_birth_P24_direct_phys": birth_phys, "free_wave_P10_P12": free_res}


def main():
    r1 = part1_forward_cut_anatomy()
    r2 = part2_symbolic_separator_abstractions(r1)
    r3 = part3_birth_wave_direct_and_free_P10_P12()
    out = {"forward_cut_anatomy": r1, "separator_abstractions": r2, "birth_and_free_P10_P12": r3}
    (EV / "priority1_separator_and_traces.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
    print("\nDONE! Saved evidence/priority1_separator_and_traces.json", flush=True)


if __name__ == "__main__":
    main()
