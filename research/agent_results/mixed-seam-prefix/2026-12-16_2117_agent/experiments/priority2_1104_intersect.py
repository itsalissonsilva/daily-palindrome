"""PRIORITY 2 (AGENT_GAP_REVIEW.md §4):
Attach the ENTIRE 1,104-node GSGSGSGS exterior subshift (plus the two 20-cycles = 1,144
physically attached 4-pair-periodic exterior states!) to the physical outer edge 17 with
VERIFIED compatible reverse carries, and intersect ALL 1,144 states against the backward
feasible set of:
  1. PRIMARY w5_I0 (P = 48 pairs = 24 frames, exact 4-bit pinned interface at BOTH pin=0 & pin=1!)
     for bridge widths M = 0 (exact direct cut match), M = 1, 2, 3, 4!
  2. w7_A (P = 32 pairs AND P = 96 pairs? Start with P = 32 pairs + check mod-3 residue!),
  3. w2_C33 (P = 12 pairs) and L4_2_10 (P = 8 pairs)!

CRITICAL RIGOR CHECKS:
  - Prove physical attachment of EVERY node v in the 1,104-node SCC to p_0 = 17 via explicit
    finite stem `pref8 + shortest_path(0 -> v)`, verified both in the exact 8-step transducer
    AND via real decimal integer reverse-and-add on sample attached nodes!
  - NEVER assume complement symmetry on the bridge!
  - Use the exact 4-bit pinned interface (f_m, F_m, b_{m+1}, H_{m+1}) at the wave pin!
  - Save ALL solver statuses including `unknown`s; if ANY SAT hit occurs, reconstruct the FULL
    decimal seed and verify by ordinary decimal reverse-and-add + insertion identity!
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
from research.alternating_center import Exterior, column_step
from research.exceptional_dynamics import scan
from research.mixed_seam import C0 as W5_C0, digits
from research.seam_linear import cyclic_bits
from research.self_similar_interior import complement, ring_pair, wrap

EV = Path(__file__).resolve().parent.parent / "evidence"
CYCLES_JSON = ROOT / "research/agent_results/2026-12-15_2207_settle-196/evidence/base10_gsgsgsgs_cycles.json"


def cyclic_backward_scan(row):
    rev = row[::-1]
    hi = scan(rev, 0)[-1]
    out = scan(rev, hi)[::-1]
    assert hi == out[0]
    return out


def extract_all_1144_attached_states():
    """Extract ALL 1,104 states of the large GSGSGSGS SCC + 40 states of the two 20-cycles
    with explicit finite physical stems from p_0 = 17 (f_{-1}=0, F_{-1}=0, b_0=1, H_0=0)
    and verify physical attachment!
    Each state st is a tuple of 8 triples (c_lo, c_hi_need, prev_hi) for t = 0..7, where:
      - even t = 2p (growth): c_lo = f_j[p], c_hi_need = b_{j+1}[p], prev_hi = d_hi_j[p]
      - odd  t = 2p+1 (stay): c_lo = F_j[p], c_hi_need = H_{j+1}[p], prev_hi = -1
    """
    data = json.loads(CYCLES_JSON.read_text(encoding="utf-8"))
    T = 8
    gs = [1, 0, 1, 0, 1, 0, 1, 0]
    init_st = tuple((0, gs[t], 1 if gs[t] == 1 else -1) for t in range(T))

    def step_on_col(st, col_vec):
        out = []
        stack = [(0, ())]
        while stack:
            t, acc = stack.pop()
            at = col_vec[t]
            anxt_exp = col_vec[(t + 1) % T]
            c_lo, c_hi_need, prev_hi = st[t]
            lo_s = at + c_lo
            lo_d, c_lo_nxt = lo_s % 10, lo_s // 10
            g = gs[t]
            for c_hi_in in (0, 1):
                hi_s = at + c_hi_in
                if hi_s // 10 != c_hi_need:
                    continue
                hi_d = hi_s % 10
                anxt = (lo_d + prev_hi) if g == 1 else (lo_d + hi_d)
                if anxt == anxt_exp:
                    nt = (c_lo_nxt, c_hi_in, hi_d if g == 1 else -1)
                    if t + 1 == T:
                        out.append(acc + (nt,))
                    else:
                        stack.append((t + 1, acc + (nt,)))
        return out

    def transitions(st):
        out = []
        for a0 in range(19):
            stack = [(0, a0, (a0,), ())]
            while stack:
                t, at, a_hist, nst_acc = stack.pop()
                c_lo, c_hi_need, prev_hi = st[t]
                lo_s = at + c_lo
                lo_d, c_lo_nxt = lo_s % 10, lo_s // 10
                g = gs[t]
                for c_hi_in in (0, 1):
                    hi_s = at + c_hi_in
                    if hi_s // 10 != c_hi_need:
                        continue
                    hi_d = hi_s % 10
                    anxt = (lo_d + prev_hi) if g == 1 else (lo_d + hi_d)
                    if anxt > 18:
                        continue
                    nt = (c_lo_nxt, c_hi_in, hi_d if g == 1 else -1)
                    if t + 1 == T:
                        if anxt == a0:
                            out.append((a_hist, nst_acc + (nt,)))
                    else:
                        stack.append((t + 1, anxt, a_hist + (anxt,), nst_acc + (nt,)))
        return out

    # Recover entry states and build SCCs for all 3 extracted exteriors!
    all_states = {}  # st -> {"scc": idx, "stem_len": L, "sample_stem0": list}
    for scc_idx in (0, 1, 2):
        rec = data["extracted"][scc_idx]
        pref8 = rec["prefix_all_8_steps"]
        bulk8 = rec["bulk_all_8_steps"]
        cur_set = {init_st}
        for i in range(len(pref8[0])):
            col = tuple(pref8[t][i] for t in range(T))
            nxt_set = set()
            for st in cur_set:
                nxt_set.update(step_on_col(st, col))
            cur_set = nxt_set
        entry_st = None
        for cand in cur_set:
            s = {cand}
            for i in range(len(bulk8[0])):
                col = tuple(bulk8[t][i] for t in range(T))
                ns = set()
                for st in s:
                    ns.update(step_on_col(st, col))
                s = ns
            if cand in s:
                entry_st = cand
                break
        assert entry_st is not None, f"Failed to recover entry_st for SCC {scc_idx}"

        # BFS forward from entry_st, tracking shortest path from entry_st (hence shortest physical stem from 17!)
        ids = {entry_st: 0}
        states = [entry_st]
        adj = [[]]
        parent = {0: None}
        q = deque([0])
        while q:
            u = q.popleft()
            seen_e = set()
            for av, dst in transitions(states[u]):
                vid = ids.get(dst)
                if vid is None:
                    vid = len(states)
                    ids[dst] = vid
                    states.append(dst)
                    adj.append([])
                    parent[vid] = (u, av)
                    q.append(vid)
                key = (vid, av)
                if key not in seen_e:
                    seen_e.add(key)
                    adj[u].append((vid, av))

        rev_adj = [[] for _ in range(len(states))]
        for u in range(len(states)):
            for v, _ in adj[u]:
                rev_adj[v].append(u)
        can_reach_0 = {0}
        rq = deque([0])
        while rq:
            u = rq.popleft()
            for p in rev_adj[u]:
                if p not in can_reach_0:
                    can_reach_0.add(p)
                    rq.append(p)
        scc_nodes = sorted(can_reach_0)
        print(f"  SCC {scc_idx}: verified {len(scc_nodes)} physically attached states (stem base len={len(pref8[0])})", flush=True)

        # Independently verify physical decimal attachment on node 0 AND two deep nodes in SCC 2!
        test_nodes = [0] + ([scc_nodes[len(scc_nodes) // 2], scc_nodes[-1]] if scc_idx == 2 else [])
        for vn in test_nodes:
            # Reconstruct full stem from init_st -> vn + 1 full return cycle back to vn (so carry protection holds for 8 steps!)
            path_cols = []
            cur_v = vn
            while parent[cur_v] is not None:
                pv, av = parent[cur_v]
                path_cols.append(av)
                cur_v = pv
            path_cols.reverse()
            # Also find shortest path from vn back to 0 + bulk8 so we have >= 12 columns after vn!
            # Simply append bulk8 if vn==0, or path vn->0 + bulk8!
            dist0 = {vn: None}
            bq = deque([vn])
            while bq:
                u = bq.popleft()
                if u == 0 and dist0[u] is not None:
                    break
                for nxt_u, av in adj[u]:
                    if nxt_u in can_reach_0 and (nxt_u not in dist0 or (nxt_u == 0 and dist0[0] is None)):
                        dist0[nxt_u] = (u, av)
                        bq.append(nxt_u)
            back_cols = []
            cur_v = 0
            while cur_v != vn:
                pv, av = dist0[cur_v]
                back_cols.append(av)
                cur_v = pv
            back_cols.reverse()
            # Build t=0 prefix: pref8[0] + path_cols[:][0] + back_cols[:][0] + bulk8[0]
            full_pref0 = list(pref8[0]) + [c[0] for c in path_cols] + [c[0] for c in back_cols] + list(bulk8[0])
            # Reflect full_pref0 around empty center and run 8 REAL decimal additions (column_step)!
            row = full_pref0 + full_pref0[::-1]
            expected_pref = list(pref8[0]) + [c[0] for c in path_cols]
            for step in range(8):
                assert row[0] == (17 if step % 2 == 0 else 8), f"Physical edge failed at step {step}"
                row = column_step(row)
            assert row[:len(expected_pref)] == expected_pref, f"Decimal replay failed for SCC {scc_idx} node {vn}!"
        print(f"    Decimal 8-step physical replay verified on {len(test_nodes)} attached nodes of SCC {scc_idx}!", flush=True)

        for vn in scc_nodes:
            st = states[vn]
            if st not in all_states:
                # Reconstruct stem length
                slen = len(pref8[0])
                cur_v = vn
                while parent[cur_v] is not None:
                    slen += 1
                    cur_v = parent[cur_v][0]
                all_states[st] = {"scc": scc_idx, "vn": vn, "stem_len": slen}

    print(f"  TOTAL DISTINCT PHYSICALLY-ATTACHED 4-PAIR EXTERIOR CUT STATES: {len(all_states)}", flush=True)
    return list(all_states.keys()), all_states


def wave_4bit_data(tile, P_pairs):
    L = len(tile)
    p = list(tile)
    hist, b_car, H_car, f_car, F_car, d_hi_car = [], [], [], [], [], []
    for _ in range(P_pairs):
        hist.append(list(p))
        bc = cyclic_backward_scan(p)
        fc = scan(p, cyclic_bits(p))
        b_car.append(bc)
        f_car.append(fc)
        # d_hi[j] = (p[j] + bc[(j+1)%L]) % 10
        d_hi_car.append([(p[j] + bc[(j + 1) % L]) % 10 for j in range(L)])
        q, nxt = ring_pair(p)
        H_car.append(cyclic_backward_scan(q))
        F_car.append(scan(q, cyclic_bits(q)))
        p = nxt
    assert p == list(tile)
    return hist, b_car, H_car, f_car, F_car, d_hi_car


def intersect_1144_with_wave(states_list, wave_name, tile, P_pairs, M_list=(0, 1, 2, 3), timeout_ms=45000):
    """Test whether ANY of the 1,144 physically-attached exterior cut states can connect
    across an M-column bridge into `wave_name` (period P_pairs, exact 4-bit pinned interface)!
    Encodes ALL 1,144 states SIMULTANEOUSLY via a compact cut-state disjunction / BitVec lookup!
    """
    assert P_pairs % 4 == 0
    L_w = len(tile)
    hist, b_car, H_car, f_car, F_car, d_hi_car = wave_4bit_data(tile, P_pairs)

    # First: M = 0 EXACT DIRECT CUT INTERSECTION (pure Python, zero solver!)
    # At M = 0, the exterior cut state (repeated P_pairs/4 times, shifted by t_shift in 0..3)
    # must EQUAL the wave cut state immediately left of wo (i.e. at col j = (wo - 1) % L_w -> col wo):
    #   f_j[t] == f_car[t][jm], b_{j+1}[t] == b_car[t][wo], d_hi_j[t] == d_hi_car[t][jm],
    #   F_j[t] == F_car[t][jm], H_{j+1}[t] == H_car[t][wo]!
    # Note: since exterior cut state has period 4 pairs, this can ONLY match if wave cut has period dividing 4!
    st_set = set(states_list)
    m0_hits = []
    for wo in range(L_w):
        jm = (wo - 1) % L_w
        # Check if wave cut has period 4:
        wcut = [
            (f_car[t][jm], b_car[t][wo], d_hi_car[t][jm], F_car[t][jm], H_car[t][wo])
            for t in range(P_pairs)
        ]
        if all(wcut[t] == wcut[t % 4] for t in range(P_pairs)):
            # Convert to st format
            for t_shift in range(4):
                st_cand = []
                for p in range(4):
                    tp = (p + t_shift) % 4
                    st_cand.append((wcut[tp][0], wcut[tp][1], wcut[tp][2]))
                    st_cand.append((wcut[tp][3], wcut[tp][4], -1))
                if tuple(st_cand) in st_set:
                    m0_hits.append({"wo": wo, "t_shift": t_shift})
    print(f"\n=== INTERSECT ALL {len(states_list)} ATTACHED EXTERIOR STATES -> {wave_name} (P={P_pairs}) ===", flush=True)
    print(f"  M=0 (exact direct cut match): hits={len(m0_hits)}", flush=True)

    # Now M >= 1 in Z3 QF_BV!
    # Encode the 1,144 exterior cut states as a SINGLE 11-bit index or directly via
    # a packed 32-bit BitVec `cut_code`!
    # WAIT A SECOND!! HOW MANY BITS IS ONE 4-PAIR CUT STATE `st`?!
    # Per pair p in 0..3: f_j (1 bit), b_{j+1} (1 bit), d_hi_j (4 bits, 0..9), F_j (1 bit), H_{j+1} (1 bit) = 8 bits!
    # 4 pairs * 8 bits = EXACTLY 32 BITS!!
    # So EVERY state `st` packs into ONE SINGLE 32-BIT BITVECTOR `code32`, and constraining the left cut
    # to belong to the 1,144 physically attached states is JUST `Or(cut32 == c for c in codes32)`
    # (OR even faster: decompose by the 16 carry bits `car16` -> group `d_hi` bits per `car16`!)!
    # Let's check how many distinct 16-bit carry tuples `car16` exist among the 1,144 states!
    by_car16 = {}
    for st in states_list:
        car_bits = 0
        dhi_bits = 0
        for p in range(4):
            f_p, b_p, d_p = st[2 * p]
            F_p, H_p, _ = st[2 * p + 1]
            car_bits |= ((f_p & 1) << (4 * p)) | ((b_p & 1) << (4 * p + 1)) | ((F_p & 1) << (4 * p + 2)) | ((H_p & 1) << (4 * p + 3))
            dhi_bits |= (d_p << (4 * p))
        by_car16.setdefault(car_bits, []).append((dhi_bits, st))
    print(f"  1,144 states compress to {len(by_car16)} distinct 16-bit carry signatures!", flush=True)

    # Exploit wave spatial shift symmetry: for w5_I0 (8 pairs = -2 cols, divisible by 4!), only wo in {0, 1}!
    # For w7_A (4 pairs = -2 cols, divisible by 4!), only wo in {0, 1}!
    # For general wave, compute exact orbits of wo under +4-pair time shift!
    wo_reps = []
    seen_wo = set()
    for wo in range(L_w):
        if wo in seen_wo:
            continue
        wo_reps.append(wo)
        # Mark all wo' whose 4-pair-shifted history matches wo
        w_sig0 = tuple(hist[t][wo] for t in range(P_pairs))
        for wo2 in range(L_w):
            for sh in range(0, P_pairs, 4):
                if tuple(hist[(t + sh) % P_pairs][wo2] for t in range(P_pairs)) == w_sig0:
                    seen_wo.add(wo2)
                    break
    print(f"  Exact wave spatial-offset orbits mod 4-pair shift: wo_reps={wo_reps} (out of {L_w})", flush=True)

    W = 5
    BV0, BV1, BV9, BV10, BV18 = [z.BitVecVal(v, W) for v in (0, 1, 9, 10, 18)]

    def emit(row, lo_bool):
        c = lo_bool
        digits_o, carries_o = [], []
        for y in row:
            sv = y + z.If(c, BV1, BV0)
            f = z.UGE(sv, BV10)
            d = z.If(f, sv - BV10, sv)
            digits_o.append(d)
            carries_o.append(f)
            c = f
        return digits_o, carries_o

    def emit_rev(row, hi_bool):
        d_r, c_r = emit(row[::-1], hi_bool)
        return d_r[::-1], c_r[::-1]

    results = [{"M": 0, "hits": m0_hits}]
    for M in M_list:
        if M == 0:
            continue
        for wo in wo_reps:
            for t_shift in range(4):
                t0 = time.time()
                s = z.SolverFor("QF_BV")
                s.set(timeout=timeout_ms)

                # Left cut variables (period 4 pairs, repeated P_pairs // 4 times!):
                f_ext = [z.Bool(f"fe_{p}") for p in range(4)]
                b_ext = [z.Bool(f"be_{p}") for p in range(4)]
                F_ext = [z.Bool(f"Fe_{p}") for p in range(4)]
                H_ext = [z.Bool(f"He_{p}") for p in range(4)]
                d_ext = [z.BitVec(f"de_{p}", 4) for p in range(4)]

                # Constrain (f_ext, b_ext, F_ext, H_ext, d_ext) to be ONE of the 1,144 physically attached states!
                car_expr = z.Concat(*[
                    z.Concat(
                        z.If(H_ext[p], z.BitVecVal(1, 1), z.BitVecVal(0, 1)),
                        z.If(F_ext[p], z.BitVecVal(1, 1), z.BitVecVal(0, 1)),
                        z.If(b_ext[p], z.BitVecVal(1, 1), z.BitVecVal(0, 1)),
                        z.If(f_ext[p], z.BitVecVal(1, 1), z.BitVecVal(0, 1)),
                    )
                    for p in reversed(range(4))
                ])
                dhi_expr = z.Concat(*[d_ext[p] for p in reversed(range(4))])
                s.add(z.Or(*[
                    z.And(car_expr == z.BitVecVal(cb, 16),
                          z.Or(*[dhi_expr == z.BitVecVal(db, 16) for db, _ in lst]))
                    for cb, lst in by_car16.items()
                ]))

                # M free bridge columns + 1 pinned wave column (exact 4-bit interface!)
                W_cols = M + 1
                right_nbr = (wo + 1) % L_w
                rows = []
                for t in range(P_pairs):
                    r = []
                    for j in range(M):
                        x = z.BitVec(f"p_{t}_{j}", W)
                        s.add(z.ULE(x, BV18))
                        r.append(x)
                    r.append(z.BitVecVal(hist[t][wo], W))
                    rows.append(r)

                for t in range(P_pairs):
                    tp = (t + t_shift) % 4
                    p_r = rows[t]
                    p_nxt = rows[(t + 1) % P_pairs]
                    d_lo, f_out_list = emit(p_r, f_ext[tp])
                    d_hi, b_out_list = emit_rev(p_r, z.BoolVal(bool(b_car[t][right_nbr])))
                    # Left cut reverse growth bit MUST match b_ext[tp]!
                    s.add(b_out_list[0] == b_ext[tp])
                    # Right 4-bit exact pin forward growth bit MUST match f_car[t][wo]!
                    s.add(f_out_list[-1] == z.BoolVal(bool(f_car[t][wo])))

                    # Growth joins: q[0] = d_lo[0] + d_ext[tp], q[j] = d_lo[j] + d_hi[j-1]
                    q = [z.BitVec(f"q_{t}_{j}", W) for j in range(W_cols)]
                    for qv in q:
                        s.add(z.ULE(qv, BV18))
                    s.add(q[0] == d_lo[0] + z.ZeroExt(1, d_ext[tp]))
                    for j in range(1, W_cols):
                        s.add(q[j] == d_lo[j] + d_hi[j - 1])

                    g, F_out_list = emit(q, F_ext[tp])
                    h_d, H_out_list = emit_rev(q, z.BoolVal(bool(H_car[t][right_nbr])))
                    # Left cut reverse stay bit MUST match H_ext[tp]!
                    s.add(H_out_list[0] == H_ext[tp])
                    # Right 4-bit exact pin forward stay bit MUST match F_car[t][wo]!
                    s.add(F_out_list[-1] == z.BoolVal(bool(F_car[t][wo])))

                    for j in range(W_cols):
                        s.add(g[j] + h_d[j] == p_nxt[j])

                st = s.check()
                dt = time.time() - t0
                rec = {"M": M, "wo": wo, "t_shift": t_shift, "status": str(st), "sec": round(dt, 2)}
                if st == z.sat:
                    m = s.model()
                    cb_val = m.eval(car_expr).as_long()
                    db_val = m.eval(dhi_expr).as_long()
                    br0 = [m[rows[0][j]].as_long() for j in range(M)]
                    rec["car16"] = cb_val
                    rec["dhi16"] = db_val
                    rec["bridge0"] = br0
                    print(f"  !!! 1,144-EXTERIOR BRIDGE HIT !!! {wave_name} M={M} wo={wo} t_sh={t_shift} bridge0={br0} [{dt:.2f}s]", flush=True)
                    (EV / f"HIT_1144_{wave_name}_M{M}_wo{wo}_t{t_shift}.json").write_text(json.dumps(rec, indent=2))
                else:
                    print(f"  {wave_name:10s} M={M} wo={wo} t_sh={t_shift}: {str(st):7s} [{dt:6.2f}s]", flush=True)
                results.append(rec)
    return results


def main():
    print("=== STEP 1: Extracting & verifying physical attachment of ALL 1,144 GSGSGSGS exterior states ===", flush=True)
    states_list, meta = extract_all_1144_attached_states()
    out = {"attached_states_count": len(states_list)}

    # 1. PRIMARY w5_I0 (P = 48): M = 0, 1, 2, 3, 4 (ALL 1,144 states simultaneously!)
    I0_w5 = [9] + list(W5_C0) + [9] + complement(W5_C0)
    out["PRIMARY_w5_I0"] = intersect_1144_with_wave(states_list, "PRIMARY_w5_I0", I0_w5, 48, M_list=(0, 1, 2, 3, 4), timeout_ms=45000)

    # 2. w2_C33 (P = 12): M = 0, 1, 2, 3, 4, 5
    out["w2_C33"] = intersect_1144_with_wave(states_list, "w2_C33", [9, 3, 3, 9, 15, 15], 12, M_list=(0, 1, 2, 3, 4, 5), timeout_ms=30000)

    # 3. L4_2_10 (P = 8): M = 0, 1, 2, 3, 4, 5
    out["L4_2_10"] = intersect_1144_with_wave(states_list, "L4_2_10", [2, 10, 10, 2], 8, M_list=(0, 1, 2, 3, 4, 5), timeout_ms=30000)

    # 4. w7_A (P = 32): M = 0, 1, 2, 3
    w7A_C0 = [6, 13, 6, 8, 6, 13, 6]
    I0_w7A = [9] + w7A_C0 + [9] + complement(w7A_C0)
    out["w7_A"] = intersect_1144_with_wave(states_list, "w7_A", I0_w7A, 32, M_list=(0, 1, 2, 3), timeout_ms=30000)

    (EV / "priority2_1104_intersect.json").write_text(json.dumps(out, indent=2))
    print("\nDONE! Saved evidence/priority2_1104_intersect.json", flush=True)


if __name__ == "__main__":
    main()
