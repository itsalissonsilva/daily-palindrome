"""Focused Fast Experiment:
1. Exact 1-gram, 2-gram, 3-gram interior coverage of real 196 (t=2115..4025) vs U1 (depth >= 1)!
   - Specifically: how many of U1's legal 2-grams and 3-grams appear on real 196?
2. Exact ancestry depth of original sub2, sub2_at_2118, AND repaired sub2 (even pads 4,4,6 -> mod99=11,
   matching (12,11,9,2) through offset 3, failing at offset 4)!
   - Also check whether ANY depth >= 2, >= 3, >= 4 882-digit substitute exists matching (12,11,9,2)
     and failing at offset 4!
3. Fast exact CEGAR in structural_separator using COMPACT DFAs (<= 30 states each):
   - no_GoE_00odd00 (7-state DFA forbidding (0,0,odd,0,0), Lean-proved for ALL depth>=1!)
   - PalCarryGrowth (7-state DFA: 100% palindromic carry vector on growth, superset of Bad_0!)
   - Bad_0 (23-state DFA: exact growth->Free!)
   - anchor_prefix4 (DFA recognizing the (12,11,9,r<=8) anchor class & its 3 block images!)
   - B0, B1, mod11!
4. Check whether `196` (t=2115..4025) has ANY forbidden 3-gram or 4-gram that `delayed_t291` contains,
   and check exact polynomial divisibility by `7 + 18z + 7z^2` along 196!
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
from test_U1_cegar_and_kgrams import exact_parents_rows, max_ancestry_depth_bounded
from test_checkpoint_backward_growth_code import build_dfa_grows, build_dfa_palindromic_carry_growth
from test_regular_cegar import build_dfa_mod11_of_step, build_dfa_no_triple_zero_1_3

EV = Path(__file__).resolve().parent.parent / "evidence"


def build_dfa_no_00odd00():
    """Exact minimal DFA accepting folded words that do NOT contain (0,0,odd,0,0) anywhere
    in the full symmetric row (including across the center!).
    States track last symbols / pending match of (0,0,odd,0,0):
      0: start / other
      1: saw 0
      2: saw 0,0
      3: saw 0,0,odd
      4: saw 0,0,odd,0
      5: BAD (saw 0,0,odd,0,0)
      6: ACC (finished safely at center)
    Note: at center, a half-word ending in (..., 0, 0) reflects to (..., 0, 0, 0, 0) (even) or
    (..., 0, 0, 2d, 0, 0) (odd, 2d is EVEN, never odd!).
    Wait: what about (..., 0, 0, odd, 0) + even center? Reflects to (..., 0, 0, odd, 0, 0, odd, 0, 0) -> CONTAINS (0,0,odd,0,0)!!
    And (..., 0, 0, odd) + odd center 0 (2d=0)? Reflects to (..., 0, 0, odd, 0, odd, 0, 0) -> NO (only one 0).
    So at even center (sym==19): state 4 -> BAD! (Because ...0,0,odd,0 | 0,odd,0,0 has 0,0,odd,0,0!)
    """
    A = fa.ALPHA_SIZE
    tr = []
    for st in range(7):
        if st in (5, 6):
            tr.append([st] * A)
            continue
        r = []
        for s in range(A):
            if s < 19:
                is0 = (s == 0)
                is_odd = (s % 2 == 1)
                if st == 0:
                    ns = 1 if is0 else 0
                elif st == 1:
                    ns = 2 if is0 else 0
                elif st == 2:
                    ns = 2 if is0 else (3 if is_odd else 0)
                elif st == 3:
                    ns = 4 if is0 else 0
                elif st == 4:
                    ns = 5 if is0 else 0
                r.append(ns)
            elif s == 19:
                # Even center: state 4 reflects ...0,0,odd,0 | 0,... -> BAD!
                r.append(5 if st == 4 else 6)
            else:
                # Odd center 2d (always even): if 2d == 0 and st == 4 -> ...0,0,odd,0,0 -> BAD!
                d = s - 20
                r.append(5 if (st == 4 and d == 0) else 6)
        tr.append(r)
    return fa.DFA(7, 0, tr, {6}).minimize()


def build_dfa_anchor_prefix_family():
    """Exact small DFA recognizing the anchor's safe prefix class from STRUCTURAL_PROOF.md:
    starts with (12, 11, 9, r<=8) OR its block images (3, 5, 1, >=10) OR (6, 10) OR (13, ...)!"""
    A = fa.ALPHA_SIZE
    # States:
    # 0: start
    # 1: saw 12; 2: saw 12,11; 3: saw 12,11,9
    # 4: saw 3; 5: saw 3,5; 6: saw 3,5,1
    # 7: saw 6
    # 8: MATCH sink; 9: OTHER sink
    tr = [[9] * A for _ in range(10)]
    tr[8] = [8] * A
    tr[9] = [9] * A
    # State 0
    tr[0][12] = 1
    tr[0][3] = 4
    tr[0][6] = 7
    tr[0][13] = 8
    # 12 -> 11 -> 9 -> 0..8
    tr[1][11] = 2
    tr[2][9] = 3
    for r in range(9):
        tr[3][r] = 8
    # 3 -> 5 -> 1 -> 10..18
    tr[4][5] = 5
    tr[5][1] = 6
    for r in range(10, 19):
        tr[6][r] = 8
    # 6 -> 10
    tr[7][10] = 8
    return fa.DFA(10, 0, tr, {8}).minimize()


def main():
    anchor = 196
    for _ in range(2115):
        anchor = step(anchor)

    print("=== PART 1: Exact Interior k-Gram Coverage of Real 196 (t=2115..4025) ===", flush=True)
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
    miss2 = [(a, b) for a in range(19) for b in range(19) if (a, b) not in g2]
    print(f"  Real 196 (t=2115..4025) half-word interior: 1-grams={len(g1)}/19, 2-grams={len(g2)}/361, 3-grams={len(g3)}/6859", flush=True)
    print(f"  Missing 2-grams ({len(miss2)}): {miss2}", flush=True)

    # Check if delayed_t291 (the exact Bad_0 checkpoint!) contains ANY 3-gram missing from real 196 (t=2115..4025)!
    d = 1000206827388999999095750
    for _ in range(291):
        d = step(d)
    pr_d = row(d)
    hl_d = len(pr_d) // 2
    d_3grams = {(pr_d[i], pr_d[i + 1], pr_d[i + 2]) for i in range(hl_d - 2)}
    d_not_in_196 = sorted(d_3grams - g3)
    print(f"  delayed_t291 interior 3-grams: total={len(d_3grams)}, NOT in 196(2115..4025)={len(d_not_in_196)}: {d_not_in_196[:10]}", flush=True)

    print("\n=== PART 2: Exact Ancestry Depth of sub2, sub2_at_2118, and Repaired sub2 ===", flush=True)
    sub2 = matching_prefix()
    sub2_2118 = step(step(step(sub2)))
    d_sub2, _ = max_ancestry_depth_bounded(row(sub2), max_d=4, branch_cap=20)
    d_sub2_2118, _ = max_ancestry_depth_bounded(row(sub2_2118), max_d=6, branch_cap=20)
    print(f"  sub2 (original, w=882): max_depth = {d_sub2}", flush=True)
    print(f"  sub2_at_2118 (w=883):   max_depth (capped at 6) = {d_sub2_2118}", flush=True)

    # Repaired sub2: (12, 11, 9, 2, 8) + 0^8 + 4 + 0^8 + 4 + 0^8 + 6 + 0... -> sum%9 matches anchor!
    half_rep = (12, 11, 9, 2, 8) + (0,) * 8 + (4,) + (0,) * 8 + (4,) + (0,) * 8 + (6,) + (0,) * (441 - 32)
    p_rep = half_rep + half_rep[::-1]
    n_rep = realize(p_rep)
    # Also adjust n_rep mod 11 = 0 by shifting pairs at index 0 (sum 12) and index 2 (sum 9)!
    # Wait: even width n_rep: n_rep + rev(n_rep) is AUTOMATICALLY 0 mod 11; adjust n_rep % 11 == 0!
    # Moving 1 unit at index 0 changes n by 1 - 10^881 == 2 mod 11!
    for delta in range(11):
        cand = n_rep + delta * (1 - 10 ** 881) if delta <= 5 else n_rep - (11 - delta) * (1 - 10 ** 881)
        if cand > 0 and len(str(cand)) == 882 and row(cand) == p_rep and cand % 99 == 11:
            n_rep = cand
            break
    cur = n_rep
    ev_rep = []
    for k in range(6):
        ev_rep.append((len(str(cur)), cur % 99, list(row(cur)[:4]), max(row(cur)), str(cur) == str(cur)[::-1]))
        cur = step(cur)
    d_rep, _ = max_ancestry_depth_bounded(p_rep, max_d=8, branch_cap=20)
    print(f"  REPAIRED sub2 (w=882, mod99={n_rep%99}): max_depth (capped at 8) = {d_rep}!", flush=True)
    for k, rec in enumerate(ev_rep):
        print(f"    offset {k}: w={rec[0]} mod99={rec[1]:2d} pref4={rec[2]} max={rec[3]:2d} pal={rec[4]}", flush=True)

    print("\n=== PART 3: Compact Exact CEGAR (no_00odd00, PalCarryGrowth, Bad0, AnchorPrefix4) ===", flush=True)
    t = fa.FoldedTransducer()
    B0 = fa.dfa_F()
    B1 = fa.preimage_dfa(t, B0)
    G = build_dfa_grows()
    Bad0 = G.intersect(B1).minimize()
    PalG = build_dfa_palindromic_carry_growth()
    d_noGoE = build_dfa_no_00odd00()
    d_anc4 = build_dfa_anchor_prefix_family()
    d_mod11 = build_dfa_mod11_of_step()

    assert d_noGoE.accepts(fa.encode_int(anchor))
    assert not d_noGoE.accepts(fa.encode_int(sub2))
    assert d_anc4.accepts(fa.encode_int(anchor))
    assert d_anc4.accepts(fa.encode_int(step(anchor)))
    assert d_anc4.accepts(fa.encode_int(step(step(anchor))))
    assert d_anc4.accepts(fa.encode_int(step(step(step(anchor)))))

    cegar = []
    for name, machs in [
        ("C1_B0_B1_noGoE", [B0, B1, d_noGoE]),
        ("C2_B0_B1_noGoE_PalG", [B0, B1, d_noGoE, PalG]),
        ("C3_B0_B1_noGoE_anc4", [B0, B1, d_noGoE, d_anc4]),
        ("C4_B0_B1_Bad0_PalG_anc4", [B0, B1, Bad0, PalG, d_anc4]),
        ("C5_B0_B1_noGoE_anc4_mod11", [B0, B1, d_noGoE, d_anc4, d_mod11]),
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
            ch = []
            for w in res["chain"]:
                n = fa.decode_one_int(w)
                y = fa.step_int(n)
                ch.append({"in": n, "in_c": list(labels[part.run_state(w)]), "out": y, "out_c": list(labels[part.run_state(fa.encode_int(y))])})
            term_n = fa.decode_one_int(res["terminal"])
            rec["chain"] = ch
            rec["terminal"] = term_n
            print(f"  [{name}] part_st={part.num_states} -> closed=False (len={len(ch)}) [{dt:.2f}s]", flush=True)
            for c in ch:
                print(f"      {c['in']} {c['in_c']} -> {c['out']} {c['out_c']}", flush=True)
            print(f"      terminal: {term_n}", flush=True)
        cegar.append(rec)

    print("\n=== PART 4: Check Divisibility by P_0(z) = 7 + 18z + 7z^2 along Real 196 (t=0..2125) ===", flush=True)
    # Evaluate P_t(alpha_+) in Q(sqrt(2)) using exact integer arithmetic: alpha_+ = (-9 + 4*sqrt(2)) / 7!
    # Track 7^{deg} * P_t(alpha_+) = a + b*sqrt(2) mod a large prime p where 2 is a QR, e.g., p = 10^9 + 7?
    # Better: p = 1000000009 (10^9+9 == 1 mod 8 -> 2 is a QR mod p!).
    p_mod = 1000000009
    # Find sqrt(2) mod p_mod via Tonelli-Shanks / pow since (p-1)//4 etc.; or just check p = 1000003? No, use 7*z^2 + 18*z + 7 == 0 mod p!
    # Pick p = 1000000007 -> 2^((p-1)/2) mod p: p%8 = 7 -> 2 IS a quadratic residue mod 10^9+7!
    p_mod = 1000000007
    s2 = pow(2, (p_mod + 1) // 4, p_mod)
    assert (s2 * s2) % p_mod == 2
    inv7 = pow(7, p_mod - 2, p_mod)
    alpha_p = ((-9 + 4 * s2) * inv7) % p_mod
    alpha_m = ((-9 - 4 * s2) * inv7) % p_mod
    assert (7 * alpha_p * alpha_p + 18 * alpha_p + 7) % p_mod == 0
    assert (7 * alpha_m * alpha_m + 18 * alpha_m + 7) % p_mod == 0
    x = 196
    zero_hits = []
    for tt in range(2126):
        pr = row(x)
        # Evaluate P_t(alpha_p) mod p_mod
        val = 0
        pw = 1
        for coeff in pr:
            val = (val + coeff * pw) % p_mod
            pw = (pw * alpha_p) % p_mod
        if val == 0:
            zero_hits.append(tt)
        x = step(x)
    print(f"  Times t in 0..2125 where (7+18z+7z^2) | P_t(z) mod {p_mod}: {zero_hits}", flush=True)

    out = {
        "kgrams_196_2115_4025": {"g1": len(g1), "g2": len(g2), "g3": len(g3), "missing_g2": miss2, "delayed_t291_3grams_not_in_196": d_not_in_196},
        "sub2_depths": {"orig": d_sub2, "at_2118_cap6": d_sub2_2118, "repaired_cap8": d_rep, "repaired_ev": ev_rep},
        "compact_cegar": cegar,
        "P0_divides_Pt_mod_1e9p7": zero_hits,
    }
    (EV / "repaired_sub2_kgrams_cegar2.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
    print("\nSaved evidence/repaired_sub2_kgrams_cegar2.json", flush=True)


if __name__ == "__main__":
    main()
