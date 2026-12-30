"""Fast U1 CEGAR, k-gram coverage of real 196 (t=2115..4025), and depth test of repaired sub2!
1. Run structural_separator.decide with U_1 = T(Legal) (450 states) + (B0, B1) and + mod11!
2. Measure exact 1-gram, 2-gram, 3-gram coverage of real 196 (t=2115..4025) vs U_1 (depth>=1)!
3. Test the exact ancestry depth of repaired sub2 variants (matching (12,11,9,2), mod 99=11,
   failing at offset 4, avoiding Garden-of-Eden (0,0,odd,0,0)): can a depth>=2, >=3, >=4
   882-digit substitute match (12,11,9,2) and fail at offset 4?!
"""
import json
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT))

from research.first_depth import step, row, realize
from research.spectral_twins import comparison, matching_prefix
from research.structural_separator import fa, features, decide
from deep_bad_pullback_and_controls import image_dfa
from test_algebraic_and_code_invariants import has_predecessor_row
from test_regular_cegar import build_dfa_mod11_of_step

EV = Path(__file__).resolve().parent.parent / "evidence"


def exact_parents_rows(z_row, limit=200):
    """Return up to `limit` distinct genuine parent mirror-sum rows of `z_row` (stay or growth)."""
    L = len(z_row)
    parents = []
    for g in (0, 1):
        w_p = L - g
        if w_p <= 0:
            continue
        half = w_p // 2
        # First do forward DP to prune dead states, then DFS backward to reconstruct valid parents!
        dp = [None] * (half + 1)
        dp[0] = {(0, g, 1 if g == 1 else 0)}
        for i in range(half):
            nxt = set()
            v = z_row[i]
            q_lo = 1 if i == 0 else 0
            for a, b, c in dp[i]:
                for f in (0, 1):
                    for e in (0, 1):
                        if g == 0:
                            num = v + 10 * (f + b) - a - e
                            if num % 2 != 0:
                                continue
                            q = num // 2
                        else:
                            q = v + 10 * f - a - c
                        if not (q_lo <= q <= 18):
                            continue
                        if (q + a) // 10 != f or (q + e) // 10 != b:
                            continue
                        l = (q + a) % 10
                        h = (q + e) % 10
                        if v == l + (h if g == 0 else c):
                            nxt.add((f, e, 0 if g == 0 else h))
            dp[i + 1] = nxt
            if not nxt:
                break
        if not dp[half]:
            continue
        # Backward reachability set from center!
        good_end = set()
        center_q = {}
        if w_p % 2 == 0:
            for st in dp[half]:
                a, b, c = st
                if a == b and (g == 0 or z_row[half] == 2 * c):
                    good_end.add(st)
        else:
            v = z_row[half]
            q_lo = 1 if half == 0 else 0
            for st in dp[half]:
                a, b, c = st
                for f in (0, 1):
                    for e in (0, 1):
                        if not (f == b and e == a):
                            continue
                        if g == 0:
                            num = v + 10 * (f + b) - a - e
                            if num % 2 != 0:
                                continue
                            q = num // 2
                        else:
                            q = v + 10 * f - a - c
                        if q_lo <= q <= 18 and q % 2 == 0 and (q + a) // 10 == f and (q + e) // 10 == b:
                            l = (q + a) % 10
                            h = (q + e) % 10
                            if v == l + (h if g == 0 else c):
                                good_end.add(st)
                                center_q.setdefault(st, []).append(q)
        if not good_end:
            continue
        # Backward DP for valid states at each i
        valid_at = [set() for _ in range(half + 1)]
        valid_at[half] = good_end
        edges = [{} for _ in range(half)]
        for i in range(half - 1, -1, -1):
            v = z_row[i]
            q_lo = 1 if i == 0 else 0
            for st in dp[i]:
                a, b, c = st
                for f in (0, 1):
                    for e in (0, 1):
                        if g == 0:
                            num = v + 10 * (f + b) - a - e
                            if num % 2 != 0:
                                continue
                            q = num // 2
                        else:
                            q = v + 10 * f - a - c
                        if not (q_lo <= q <= 18):
                            continue
                        if (q + a) // 10 != f or (q + e) // 10 != b:
                            continue
                        l = (q + a) % 10
                        h = (q + e) % 10
                        if v == l + (h if g == 0 else c):
                            nst = (f, e, 0 if g == 0 else h)
                            if nst in valid_at[i + 1]:
                                valid_at[i].add(st)
                                edges[i].setdefault(st, []).append((q, nst))
        # DFS from dp[0]
        init_st = (0, g, 1 if g == 1 else 0)
        if init_st not in valid_at[0]:
            continue
        stack = [(0, init_st, [])]
        while stack and len(parents) < limit:
            i, st, acc = stack.pop()
            if i == half:
                if w_p % 2 == 0:
                    parents.append(tuple(acc + acc[::-1]))
                else:
                    for cq in center_q[st]:
                        parents.append(tuple(acc + [cq] + acc[::-1]))
                        if len(parents) >= limit:
                            break
            else:
                for q, nst in edges[i].get(st, []):
                    stack.append((i + 1, nst, acc + [q]))
    return parents


def max_ancestry_depth_bounded(z_row, max_d=5, branch_cap=50):
    """Check if z_row has a genuine ancestor at depth d = 1..max_d (BFS/DFS with branch cap)."""
    cur = {tuple(z_row)}
    for d in range(1, max_d + 1):
        nxt = set()
        for r in cur:
            for p in exact_parents_rows(r, limit=branch_cap):
                nxt.add(p)
                if len(nxt) >= branch_cap * 4:
                    break
            if len(nxt) >= branch_cap * 4:
                break
        if not nxt:
            return d - 1, []
        cur = nxt
    return max_d, list(cur)[:3]


def main():
    anchor = 196
    for _ in range(2115):
        anchor = fa.step_int(anchor)

    print("=== PART 1: U1 = T(Legal) CEGAR in structural_separator ===", flush=True)
    t = fa.FoldedTransducer()
    W = fa.dfa_W()
    U1 = image_dfa(t, W)
    B0 = fa.dfa_F()
    B1 = fa.preimage_dfa(t, B0)
    d_mod11 = build_dfa_mod11_of_step()

    cegar_res = []
    for name, machs in [
        ("U1_B0_B1", [B0, B1, U1]),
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
                chain_info.append({
                    "in": n, "in_c": list(labels[part.run_state(w)]),
                    "out": y, "out_c": list(labels[part.run_state(fa.encode_int(y))]),
                    "in_in_U1": U1.accepts(w),
                })
            term_n = fa.decode_one_int(res["terminal"])
            rec["chain"] = chain_info
            rec["terminal"] = term_n
            print(f"  [{name}] part_st={part.num_states} -> closed=False (len={len(chain_info)}) [{dt:.2f}s]", flush=True)
            for c in chain_info:
                print(f"      {c['in']} (U1={c['in_in_U1']}) {c['in_c']} -> {c['out']} {c['out_c']}", flush=True)
            print(f"      terminal: {term_n} (U1={U1.accepts(res['terminal'])})", flush=True)
        cegar_res.append(rec)

    print("\n=== PART 2: Exact Interior k-Gram Coverage of Real 196 (t=2115..4025) vs U1 ===", flush=True)
    g1, g2, g3 = set(), set(), set()
    x = anchor
    for tt in range(2115, 4026):
        pr = row(x)
        hl = len(pr) // 2
        for i in range(hl):
            g1.add(pr[i])
            if i + 1 < hl:
                g2.add((pr[i], pr[i + 1]))
            if i + 2 < hl:
                g3.add((pr[i], pr[i + 1], pr[i + 2]))
        x = step(x)
    print(f"  Real 196 (t=2115..4025) interior half-word coverage: 1-grams={len(g1)}/19, 2-grams={len(g2)}/361, 3-grams={len(g3)}/6859", flush=True)
    # Check if ANY 2-gram is missing!
    miss2 = [(a, b) for a in range(19) for b in range(19) if (a, b) not in g2]
    print(f"  Missing 2-grams: {miss2}", flush=True)

    print("\n=== PART 3: Exact Ancestry Depth of Repaired sub2 Substitutes & sub2_at_2118 ===", flush=True)
    sub2 = matching_prefix()
    sub2_2118 = step(step(step(sub2)))
    d_sub2, _ = max_ancestry_depth_bounded(row(sub2), max_d=5)
    d_sub2_2118, anc_2118 = max_ancestry_depth_bounded(row(sub2_2118), max_d=6, branch_cap=30)
    print(f"  sub2 (original, w=882): max_depth = {d_sub2}", flush=True)
    print(f"  sub2_at_2118 (w=883):   max_depth (capped at 6) = {d_sub2_2118}", flush=True)

    # Now test repaired sub2: half = (12, 11, 9, 2, 8) + (0,)*436 (mod 9 sum: 2*42=84 == 3 mod 9; add (4, 0..0, 4) -> +16 -> 100 == 1 mod 9,
    # Wait: 196 at 2115 has sum = 7960 == 4 mod 9, n % 9 = 2, so 2*sum(half) == 4 mod 9 -> sum(half) == 2 mod 9!
    # 12+11+9+2+8 = 42 == 6 mod 9 -> need +5 mod 9! Use TWO isolated 2s and ONE isolated 4? 2+2+4=8; use (2, 0..0, 2, 0..0, 2, 0..0, 8) = 14 == 5 mod 9!
    # Wait: check (12, 11, 9, 2, 8, 0^8, 4, 0^8, 4, 0^8, 6, 0...): sum = 42 + 14 = 56 == 2 mod 9!
    half_rep = (12, 11, 9, 2, 8) + (0,)*8 + (4,) + (0,)*8 + (4,) + (0,)*8 + (6,) + (0,)*(441 - 32)
    p_rep = half_rep + half_rep[::-1]
    n_rep = realize(p_rep)
    # Adjust mod 11 via paired digit shifts if needed (note even width -> row(n_rep) ALREADY gives n_rep + rev(n_rep) == 0 mod 11; adjust n_rep mod 11 = 0)
    # Check forward evolution & ancestry depth of p_rep!
    cur = n_rep
    ev_rep = []
    for k in range(6):
        ev_rep.append((len(str(cur)), max(row(cur)), str(cur) == str(cur)[::-1]))
        cur = step(cur)
    d_rep, _ = max_ancestry_depth_bounded(p_rep, max_d=6, branch_cap=30)
    print(f"  REPAIRED sub2 (w=882, even pads 4,4,6, sum%9={sum(p_rep)%9}, real_anc sum%9={sum(row(anchor))%9}):", flush=True)
    print(f"    forward (w, max, pal) = {ev_rep}", flush=True)
    print(f"    max_depth (capped at 6) = {d_rep}!", flush=True)

    out = {
        "U1_cegar": cegar_res,
        "196_kgrams_2115_4025": {"g1": len(g1), "g2": len(g2), "g3": len(g3), "missing_g2": miss2},
        "sub2_depths": {
            "sub2_orig": d_sub2,
            "sub2_at_2118_capped6": d_sub2_2118,
            "sub2_repaired_capped6": d_rep,
            "sub2_repaired_forward": ev_rep,
        },
    }
    (EV / "U1_cegar_and_kgrams.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
    print("\nSaved evidence/U1_cegar_and_kgrams.json", flush=True)


if __name__ == "__main__":
    main()
