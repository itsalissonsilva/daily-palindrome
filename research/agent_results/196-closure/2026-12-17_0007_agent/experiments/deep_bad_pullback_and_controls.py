"""Deep Diagnostic Experiment (§2–§3 of 196_CLOSURE_AGENT_BRIEF.md):
1. Autopsy of delayed seed 1000206827388999999095750 at t = 287..293:
   - Exact rows p, growth codes u, carry words c, alternating sums P(-1), and HOW 86 carries
     at t=290 collapse to 0 carries at t=292!
2. Exact ancestry check of sub2_at_2118 (does it have depth >= 4, or ONLY depth 3?)
   and whether a depth >= 1 (even depth >= 4!) 882-digit substitute exists matching (12,11,9,2)
   and failing at offset 4!
3. Build exact U_1 = T(Legal) and U_2 = T^2(Legal) DFAs via FoldedTransducer (image_dfa!)
   and run structural_separator.decide with (B0, B1, U1) and (B0, B1, U1, U2) + mod11!
4. Exact growth-code Bad_0 characterization & minimal DFA size check!
"""
import json
import sys
import time
from collections import deque
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT))

from research.first_depth import step, row
from research.spectral_twins import comparison, matching_prefix
from research.structural_separator import fa, features, decide
from research.width_return import block, carry_word
from test_algebraic_and_code_invariants import has_predecessor_row
from test_regular_cegar import build_dfa_mod11_of_step, build_dfa_no_triple_zero_1_3

EV = Path(__file__).resolve().parent.parent / "evidence"


def image_dfa(transducer, dfa_in):
    """Exact forward image T(L(dfa_in)) as a minimal DFA over folded mirror-sum words!
    Uses FoldedTransducer: interior edges (x, y, nr) read input x and emit output y;
    center edges (c_in, emitted_tuple) read input center c_in and emit output suffix emitted_tuple
    (length 1 or 2, ending in a center symbol >= 19!).
    """
    A = fa.ALPHA_SIZE
    # Build NFA over output alphabet A, then determinize + minimize!
    # NFA states:
    #   ("M", r, q_in)  : main state (transducer state r, input DFA state q_in)
    #   ("P", sym_last) : pending 1 output symbol (center symbol >= 19) after emitting first of 2-symbol center!
    #   ("ACC",)        : accepting sink
    start_set = frozenset({("M", transducer.START, dfa_in.start)})
    states = [start_set]
    idx = {start_set: 0}
    tr = []
    accept = set()

    # Precompute for each (r, q_in) its output transitions by output symbol y in 0..A-1
    trans_cache = {}

    def get_out(r, q_in):
        key = (r, q_in)
        if key in trans_cache:
            return trans_cache[key]
        out_map = {}
        # Interior edges
        for x, y, nr in transducer.interior_edges[r]:
            nq = dfa_in.transitions[q_in][x]
            out_map.setdefault(y, set()).add(("M", nr, nq))
        # Center edges
        for c_in, emitted in transducer.center_edges[r]:
            nq = dfa_in.transitions[q_in][c_in]
            if nq in dfa_in.accept:
                if len(emitted) == 1:
                    out_map.setdefault(emitted[0], set()).add(("ACC",))
                elif len(emitted) == 2:
                    out_map.setdefault(emitted[0], set()).add(("P", emitted[1]))
                else:
                    raise ValueError(f"Unexpected center emitted len {len(emitted)}: {emitted}")
        trans_cache[key] = out_map
        return out_map

    def gid(st):
        if st not in idx:
            idx[st] = len(states)
            states.append(st)
        return idx[st]

    for st in states:
        sid = idx[st]
        if ("ACC",) in st:
            accept.add(sid)
        row_tr = []
        # Aggregate transitions across NFA states in st
        agg = [set() for _ in range(A)]
        for item in st:
            tag = item[0]
            if tag == "M":
                om = get_out(item[1], item[2])
                for y, dests in om.items():
                    agg[y].update(dests)
            elif tag == "P":
                agg[item[1]].add(("ACC",))
            elif tag == "ACC":
                pass
        for y in range(A):
            row_tr.append(gid(frozenset(agg[y])))
        tr.append(row_tr)
    return fa.DFA(len(tr), 0, tr, accept).minimize()


def part1_delayed_autopsy():
    print("=== PART 1: Full Autopsy of Delayed Seed 1000206827388999999095750 (t = 287..293) ===", flush=True)
    d = 1000206827388999999095750
    for _ in range(287):
        d = step(d)
    info = {}
    for t in range(287, 294):
        p = row(d)
        w = len(p)
        hl = (w + 1) // 2
        c = [0] * (w + 1)
        for i in range(w):
            c[i + 1] = (p[i] + c[i]) // 10
        g = c[w]
        pm1 = sum((1 if i % 2 == 0 else -1) * v for i, v in enumerate(p))
        rec = {
            "w": w, "g": g, "mod99": d % 99, "P_m1": pm1,
            "n_carries": sum(c), "p_half": list(p[:hl]),
            "c_lo_half": c[1:hl + 1], "c_hi_half": [c[w - i] for i in range(hl)],
        }
        if g == 1:
            u = [p[i] + c[i + 1] - 10 * c[w - i] for i in range(w)]
            rec["u_half"] = u[:hl]
            rec["u_exc"] = [i for i in range(w) if u[i] in (-1, 10)]
            rec["C_m1"] = sum((1 if i % 2 == 0 else -1) * c[i + 1] for i in range(w))
        info[str(t)] = rec
        print(f"  t={t} w={w} g={g} mod99={d%99:2d} P(-1)={pm1:4d} carries={sum(c):3d}", flush=True)
        if t in (290, 291, 292):
            print(f"    p_half = {list(p[:hl])}", flush=True)
            if g == 1:
                print(f"    u_half = {rec['u_half']}", flush=True)
                # Verify pairwise u[j-1]+u[j] <= 9 at t=291!
                pairs_sum = [rec['u_half'][0]] + [rec['u_half'][j - 1] + rec['u_half'][j] for j in range(1, hl)]
                print(f"    max(u[j-1]+u[j]) = {max(pairs_sum)}, n_9s_in_p = {p.count(9)}", flush=True)
                # Inspect every 9 in p_half at t=291: show (index, f_j, b_j, left_neighbor, right_neighbor)
                nines = [(i, c[i + 1], c[w - i], p[i - 1] if i > 0 else -1, p[i + 1] if i + 1 < w else -1) for i in range(hl) if p[i] == 9]
                print(f"    9s in p_half at t={t}: {nines}", flush=True)
        d = step(d)

    # Also check how many 1-step & 2-step parents sub2_at_2118 has, and check ALL delayed palindromes for P(-1) at Bad_0!
    # Check 100 small seeds that hit Free via a GROWTH step at ODD vs EVEN width:
    odd_g_free = []
    even_g_free = []
    for s0 in range(10, 5000):
        x = s0
        for st in range(30):
            nx = step(x)
            if len(str(nx)) > len(str(x)) and max(row(nx)) < 10:
                p_prev = row(x)
                pm1_prev = sum((1 if i % 2 == 0 else -1) * v for i, v in enumerate(p_prev))
                p_cur = row(nx)
                pm1_cur = sum((1 if i % 2 == 0 else -1) * v for i, v in enumerate(p_cur))
                if len(p_cur) % 2 == 1:
                    odd_g_free.append((s0, st, len(p_cur), pm1_prev, pm1_cur))
                else:
                    even_g_free.append((s0, st, len(p_cur), pm1_prev, pm1_cur))
                break
            if max(row(x)) < 10:
                break
            x = nx
    print(f"\n  Small-seed growth->Free check (s0=10..4999):", flush=True)
    print(f"    ODD-width Free after growth: count={len(odd_g_free)}, all P_cur(-1)==0? {all(r[4]==0 for r in odd_g_free)}, sample={odd_g_free[:5]}", flush=True)
    print(f"    EVEN-width Free after growth: count={len(even_g_free)}, all P_prev(-1)==0? {all(r[3]==0 for r in even_g_free)}, fraction P_prev(-1)==0: {sum(1 for r in even_g_free if r[3]==0)}/{len(even_g_free)}", flush=True)
    return info


def part2_sub2_depth_and_repair():
    print("\n=== PART 2: Exact Ancestry Depth of sub2_at_2118 & Can Depth>=4 Mimic sub2? ===", flush=True)
    # Test: can we construct a REAL depth >= 1 (even depth >= 4!) 882-digit number matching (12,11,9,2)
    # that becomes Free at offset 4 (i.e. inside the VERY NEXT block after 2118)?!
    # Look at sub2: half = (12, 11, 9, 2, 8) + (0,)*8 + (5,) + (0,)*(hw-14).
    # Why did sub2 have depth 0? Because (0,0,5,0,0) is Garden of Eden!
    # What if we replace (5,) with (4,) or (6,) or (2,) — OR pick a REAL 1-step child T(x) matching (12,11,9,2)?
    for mid_val in (0, 2, 4, 6, 8):
        half = (12, 11, 9, 2, 8) + (0,) * 8 + (mid_val,) + (0,) * (441 - 14)
        p = half + half[::-1]
        par = has_predecessor_row(p)
        print(f"  sub2 variant with isolated {mid_val}: stay_parent={par[0]}, growth_parent={par[1]}", flush=True)
    # Wait: why did even isolated 0 fail? Check if (12, 11, 9, 2, 8, 0, 0, ...) itself has a parent!
    for prefix in [
        (12, 11, 9, 2, 8) + (0,) * 20,
        (12, 11, 9, 2, 0) + (0,) * 20,
        (12, 11, 9, 2, 6) + (0,) * 20,
        (12, 11, 9, 2, 7) + (0,) * 20,
    ]:
        p = prefix + prefix[::-1]
        par = has_predecessor_row(p)
        # Also simulate forward 5 steps to see if it fails at offset 4!
        from research.first_depth import realize
        n = realize(p)
        mx = []
        cur = n
        for _ in range(6):
            mx.append((len(str(cur)), max(row(cur))))
            cur = step(cur)
        print(f"  prefix {prefix[:6]} + 0s (w={len(p)}): parent={par}, forward (w,max)={mx}", flush=True)


def part3_U1_U2_cegar():
    print("\n=== PART 3: Exact Forward-Image Depth DFAs U_1 = T(Legal), U_2 = T^2(Legal) + CEGAR ===", flush=True)
    t = fa.FoldedTransducer()
    W = fa.dfa_W()
    t0 = time.time()
    U1 = image_dfa(t, W)
    print(f"  Built U1 = T(Legal): {U1.num_states} states [{time.time() - t0:.2f}s]", flush=True)

    # Sanity check U1 against has_predecessor_row on 50 numbers + anchor + sub1 + sub2!
    anchor = 196
    for _ in range(2115):
        anchor = fa.step_int(anchor)
    sub1 = comparison()
    sub2 = matching_prefix()
    assert U1.accepts(fa.encode_int(anchor)), "U1 must accept anchor!"
    assert not U1.accepts(fa.encode_int(sub1)), "U1 must REJECT sub1 (Garden of Eden)!"
    assert not U1.accepts(fa.encode_int(sub2)), "U1 must REJECT sub2 (Garden of Eden)!"
    for n in range(10, 200):
        w = fa.encode_int(n)
        par = has_predecessor_row(row(n))
        assert U1.accepts(w) == (par[0] or par[1]), f"U1 mismatch on {n}!"
    print("  Verified U1 DFA 100% EXACT against direct FoldInverse DP on n=10..199 + anchor + sub1 + sub2!", flush=True)

    t0 = time.time()
    U2 = image_dfa(t, U1)
    print(f"  Built U2 = T^2(Legal): {U2.num_states} states [{time.time() - t0:.2f}s]", flush=True)
    assert U2.accepts(fa.encode_int(anchor)), "U2 must accept anchor!"
    # Check U2 on sub2_at_2118 (depth 3 -> should accept!) and sub1_at_2116 (depth 1 -> should reject!)
    assert not U2.accepts(fa.encode_int(step(sub1))), "U2 must reject step(sub1) (depth 1)!"
    assert U2.accepts(fa.encode_int(step(step(sub2)))), "U2 must accept step^2(sub2)!"

    B0 = fa.dfa_F()
    B1 = fa.preimage_dfa(t, B0)
    d_mod11 = build_dfa_mod11_of_step()

    res_list = []
    for name, machs in [
        ("U1_B0_B1", [B0, B1, U1]),
        ("U1_U2_B0_B1", [B0, B1, U1, U2]),
        ("U1_B0_B1_mod11", [B0, B1, U1, d_mod11]),
    ]:
        t0 = time.time()
        part, labels = features(*machs, phase=True)
        res = decide(part, anchor)
        dt = time.time() - t0
        rec = {"name": name, "part_st": part.num_states, "closed": res["closed"], "sec": round(dt, 2)}
        if res["closed"]:
            rec["colors"] = res["colors"]
            print(f"  *** {name}: CLOSED! colors={res['colors']} [{dt:.2f}s] ***", flush=True)
        else:
            chain_info = []
            for w in res["chain"]:
                n = fa.decode_one_int(w)
                y = fa.step_int(n)
                chain_info.append({"in": n, "in_c": list(labels[part.run_state(w)]), "out": y, "out_c": list(labels[part.run_state(fa.encode_int(y))])})
            term_n = fa.decode_one_int(res["terminal"])
            rec["chain"] = chain_info
            rec["terminal"] = term_n
            print(f"  [{name}] part_st={part.num_states} -> closed=False (len={len(chain_info)}) [{dt:.2f}s]", flush=True)
            for c in chain_info:
                print(f"      {c['in']} {c['in_c']} -> {c['out']} {c['out_c']}", flush=True)
            print(f"      terminal: {term_n}", flush=True)
        res_list.append(rec)

    # Also check how many states U1 intersect Free and U2 intersect Free have!
    u1f = U1.intersect(B0).minimize()
    u2f = U2.intersect(B0).minimize()
    print(f"  Exact minimal DFAs: U1={U1.num_states}st, U2={U2.num_states}st, U1&F={u1f.num_states}st, U2&F={u2f.num_states}st", flush=True)
    return {"U1_states": U1.num_states, "U2_states": U2.num_states, "U1F_states": u1f.num_states, "U2F_states": u2f.num_states, "cegar": res_list}


def main():
    r1 = part1_delayed_autopsy()
    part2_sub2_depth_and_repair()
    r3 = part3_U1_U2_cegar()
    out = {"delayed_autopsy": r1, "U1_U2_cegar": r3}
    (EV / "bad_pullback_and_U1_U2.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
    print("\nSaved evidence/bad_pullback_and_U1_U2.json", flush=True)


if __name__ == "__main__":
    main()
