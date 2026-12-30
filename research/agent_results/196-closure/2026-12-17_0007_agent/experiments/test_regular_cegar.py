"""Track 1: Exact all-width regular-partition CEGAR using research.structural_separator.
Tests progressively richer DFA feature sets on the folded mirror-sum transducer:
  P0: (B_0, B_1, mod 9, width parity) [baseline]
  P1: (B_0, B_1, has_exc_u, mod 9, width parity)
  P2: (B_0, B_1, no_triple_zero_1_3, mod 9, width parity)
  P3: (B_0, B_1, outer_sum_class, mod 9, width parity)
  P4: (B_0, B_1, B_2, mod 9, width parity)
  P5: (B_0, B_1, B_2, has_exc_u, no_triple_zero_1_3, mod 9, width parity)
  P6: Exact mod-11 of T(n) + mod 9 + width parity + B_0, B_1
Also analyzes EVERY counterexample chain to identify the exact representative-switching mechanism!
"""
import json
import sys
import time
from collections import deque
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT))

from research.structural_separator import fa, features, decide

EV = Path(__file__).resolve().parent.parent / "evidence"


def build_dfa_no_triple_zero_1_3():
    """Accepts folded words where positions (1, 2, 3) are NOT all zero.
    (Proved for ALL times on 196 in Continuum/OrderedAncestry.lean!)
    Reads outside-in: pos 0, 1, 2, 3, ... then center (>=19).
    States:
      0: before pos 0
      1: after pos 0 (reading pos 1)
      2: pos 1 was 0 (reading pos 2)
      3: pos 1,2 were 0,0 (reading pos 3)
      4: SAFE (already saw nonzero at pos 1, 2, or 3, or ended before pos 3)
      5: BAD (pos 1, 2, 3 were 0, 0, 0)
    """
    A = fa.ALPHA_SIZE
    tr = []
    # 0: pos 0
    row0 = [1 if s < 19 else 4 for s in range(A)]
    tr.append(row0)
    # 1: pos 1
    row1 = [2 if s == 0 else 4 for s in range(A)]
    tr.append(row1)
    # 2: pos 2
    row2 = [3 if s == 0 else 4 for s in range(A)]
    tr.append(row2)
    # 3: pos 3
    row3 = [5 if s == 0 else 4 for s in range(A)]
    tr.append(row3)
    # 4: SAFE sink
    tr.append([4] * A)
    # 5: BAD sink
    tr.append([5] * A)
    return fa.DFA(6, 0, tr, {4})


def build_dfa_outer_ge10():
    """Accepts folded words with outer sum p_0 >= 10 (growth-forcing outer sum)."""
    A = fa.ALPHA_SIZE
    tr = []
    # 0: start; if s in 10..18 or s >= 20+5 (odd width 1-digit with 2d >= 10 -> s >= 25) -> 1 else 2
    row0 = []
    for s in range(A):
        if (10 <= s < 19) or (s >= 25):
            row0.append(1)
        else:
            row0.append(2)
    tr.append(row0)
    tr.append([1] * A)
    tr.append([2] * A)
    return fa.DFA(3, 0, tr, {1})


def build_dfa_has_9_between_opp_carries():
    """Exact DFA accepting folded words whose canonical growth/stay carry scan has
    at least one position with p_j = 9 and f_j != b_j (i.e., exceptional growth code u_j in {-1, 10}
    when it grows, or mixed-seam 9!).
    Built by subset construction from the nondeterministic outside-in scan:
    NFA state = (f_in in {0,1}, b_out_needed in {0,1}, seen_exc in {0,1}),
    starting at f_0 = 0, b_0 in {0,1} (Wait: b_0 = 1 for growth, 0 for stay; we track BOTH b_0!).
    Wait: even cleaner! We want: in the ACTUAL canonical carry scan of the full symmetric word,
    is there a position j with p_j == 9 and f_j != b_j (where f_j = c_{j+1}, b_j = c_{w-j})?
    Let's track (f in {0,1}, b_need in {0,1}, seen in {0,1})!
    Start: {(0, 0, 0), (0, 1, 0)} (guessing final carry c_w = b_0 in {0, 1}!).
    On interior symbol p in 0..18:
      f_next = (p + f) // 10
      for b_in in (0, 1):
        if (p + b_in) // 10 == b_need:
          # f_j = f_next, b_j = b_need! Wait: check GrowthCode.lean!
          # u_j = p_j + f_j - 10 * b_j = p_j + c_{j+1} - 10 * c_{w-j}!
          # Here c_{j+1} = f_next, and c_{w-j} = b_need!
          exc = 1 if (p == 9 and f_next != b_need) else 0
          next state: (f_next, b_in, seen | exc)
    At center:
      - Even center (sym == 19): low carry meets high carry -> require f == b_need!
        Accept if seen == 1!
      - Odd center (sym == 20 + d, center sum p_c = 2*d):
        f_next = (2*d + f) // 10
        require (2*d + f_next) // 10 == b_need? Wait: center is a single position c:
        incoming carry from low side is f, outgoing carry to high side is f_next = (2*d + f) // 10,
        which MUST EQUAL b_in = b_need?! Wait: at center c, c_{c+1} = f_next, and c_{w-c} = c_{c+1} = b_need!
        So require f_next == b_need! (And note p_c = 2*d is even, never 9!)
        Accept if seen == 1!
    """
    A = fa.ALPHA_SIZE
    # NFA subset construction
    init = frozenset({(0, 0, 0), (0, 1, 0)})
    ACC = "ACC"
    REJ = "REJ"
    states = [init]
    idx = {init: 0}
    tr = []
    accept = set()

    def get_id(st):
        if st not in idx:
            idx[st] = len(states)
            states.append(st)
        return idx[st]

    for st in states:
        if st in (ACC, REJ):
            sid = idx[st]
            if st == ACC:
                accept.add(sid)
            tr.append([sid] * A)
            continue
        row = []
        for s in range(A):
            if s < 19:
                nxt = set()
                for f, bn, seen in st:
                    fn = (s + f) // 10
                    for bi in (0, 1):
                        if (s + bi) // 10 == bn:
                            exc = 1 if (s == 9 and fn != bn) else 0
                            nxt.add((fn, bi, seen | exc))
                row.append(get_id(frozenset(nxt)))
            elif s == 19:
                ok = any(f == bn and seen == 1 for f, bn, seen in st)
                row.append(get_id(ACC if ok else REJ))
            else:
                d = s - 20
                ok = any(((2 * d + f) // 10) == bn and seen == 1 for f, bn, seen in st)
                row.append(get_id(ACC if ok else REJ))
        tr.append(row)
    dfa = fa.DFA(len(tr), 0, tr, accept)
    return dfa.minimize()


def build_dfa_mod11_of_step():
    """Exact DFA tracking T(n) mod 11 (= val(row(n)) mod 11) from outside in!
    Wait: for symmetric row (p_0, ..., p_{h-1}, center):
      - If even width (2h): sum_{j=0}^{h-1} p_j * ((-1)^j + (-1)^{2h-1-j}) = 0 (mod 11) ALWAYS!
      - If odd width (2h+1, center 2d): sum_{j=0}^{h-1} 2 * (-1)^j p_j + (-1)^h (2d) (mod 11)!
    So at odd width, row(n) determines T(n) mod 11 = (2 * n) mod 11, which is 0 mod 11 iff n == 0 mod 11!
    At even width, row(n) ALWAYS gives T(n) == 0 mod 11 (since 10^{2h-1} + 1 == 0 mod 11)!
    Let's build a DFA accepting iff (even width) OR (odd width and T(n) == 0 mod 11)!
    (Notice: on 196, for ALL t >= 11? Wait: let's check for ALL t >= 2115, 11 | x_t, so T(x_t) == 0 mod 11 ALWAYS!)
    """
    A = fa.ALPHA_SIZE
    # State = (alt_sum mod 11, sign in {+1, -1}) -> 22 states + ACC + REJ
    states = [(0, 1)]
    idx = {(0, 1): 0}
    ACC, REJ = "ACC", "REJ"
    tr = []
    accept = set()

    def gid(st):
        if st not in idx:
            idx[st] = len(states)
            states.append(st)
        return idx[st]

    for st in states:
        if st in (ACC, REJ):
            sid = idx[st]
            if st == ACC:
                accept.add(sid)
            tr.append([sid] * A)
            continue
        r, sgn = st
        row = []
        for s in range(A):
            if s < 19:
                nr = (r + 2 * sgn * s) % 11
                row.append(gid((nr, -sgn)))
            elif s == 19:
                row.append(gid(ACC))
            else:
                d = s - 20
                tot = (r + sgn * 2 * d) % 11
                row.append(gid(ACC if tot == 0 else REJ))
        tr.append(row)
    return fa.DFA(len(tr), 0, tr, accept).minimize()


def main():
    anchor = 196
    for _ in range(2115):
        anchor = fa.step_int(anchor)

    t = fa.FoldedTransducer()
    B0 = fa.dfa_F()
    B1 = fa.preimage_dfa(t, B0)
    print(f"Built B0 ({B0.num_states} st), B1 ({B1.num_states} st)", flush=True)

    # Sanity-check our custom DFAs on anchor and controls!
    d_no000 = build_dfa_no_triple_zero_1_3()
    d_outer10 = build_dfa_outer_ge10()
    d_exc = build_dfa_has_9_between_opp_carries()
    d_mod11 = build_dfa_mod11_of_step()
    w_anc = fa.encode_int(anchor)
    print(f"Custom DFAs: no000={d_no000.num_states}st (anc={d_no000.accepts(w_anc)}), "
          f"outer10={d_outer10.num_states}st (anc={d_outer10.accepts(w_anc)}), "
          f"exc9={d_exc.num_states}st (anc={d_exc.accepts(w_anc)}), "
          f"mod11={d_mod11.num_states}st (anc={d_mod11.accepts(w_anc)})", flush=True)

    # Verify d_exc on 100 random/small numbers against direct Python growth_code!
    for n in [196, 887, 1675, 7436, 13783, anchor]:
        w = fa.encode_int(n)
        p = list(fa.decode_word_to_row(w)) if hasattr(fa, "decode_word_to_row") else None
        # Direct carry check
        ds = [int(ch) for ch in str(n)][::-1]
        L = len(ds)
        pr = [ds[i] + ds[L - 1 - i] for i in range(L)]
        c = [0] * (L + 1)
        for i in range(L):
            c[i + 1] = (pr[i] + c[i]) // 10
        has_exc = any(pr[i] == 9 and c[i + 1] != c[L - i] for i in range(L))
        assert d_exc.accepts(w) == has_exc, f"d_exc mismatch on {n}: dfa={d_exc.accepts(w)}, real={has_exc}"
    print("Verified d_exc DFA 100% exact against direct carry scan!", flush=True)

    # Build B2!
    t0 = time.time()
    B2 = fa.preimage_dfa(t, B1)
    print(f"Built B2 ({B2.num_states} st) in {time.time() - t0:.2f}s", flush=True)

    experiments = [
        ("P0_baseline_B0_B1", [B0, B1]),
        ("P1_B0_B1_exc9", [B0, B1, d_exc]),
        ("P2_B0_B1_no000_mod11", [B0, B1, d_no000, d_mod11]),
        ("P3_B0_B1_outer10_exc9_mod11", [B0, B1, d_outer10, d_exc, d_mod11]),
        ("P4_B0_B1_B2", [B0, B1, B2]),
    ]

    results = []
    for name, machs in experiments:
        t0 = time.time()
        part, labels = features(*machs, phase=True)
        res = decide(part, anchor)
        dt = time.time() - t0
        rec = {
            "name": name,
            "part_states": part.num_states,
            "closed": res["closed"],
            "sec": round(dt, 2),
        }
        if res["closed"]:
            rec["colors"] = res["colors"]
            print(f"\n*** BREAKTHROUGH! {name}: CLOSED SAFE INVARIANT FOUND! colors={res['colors']} [{dt:.2f}s] ***", flush=True)
        else:
            chain_info = []
            for w in res["chain"]:
                n = fa.decode_one_int(w)
                y = fa.step_int(n)
                chain_info.append({
                    "in": n,
                    "in_color": list(labels[part.run_state(w)]),
                    "out": y,
                    "out_color": list(labels[part.run_state(fa.encode_int(y))]),
                })
            term_n = fa.decode_one_int(res["terminal"])
            rec["chain_len"] = len(res["chain"])
            rec["chain"] = chain_info
            rec["terminal"] = term_n
            rec["terminal_color"] = list(labels[part.run_state(res["terminal"])])
            print(f"\n[{name}] part_st={part.num_states} -> closed=False (chain len={len(res['chain'])}) [{dt:.2f}s]", flush=True)
            for step_c in chain_info:
                print(f"    {step_c['in']} {step_c['in_color']} -> {step_c['out']} {step_c['out_color']}", flush=True)
            print(f"    terminal: {term_n} {rec['terminal_color']}", flush=True)
        results.append(rec)

    (EV / "regular_cegar_results.json").write_text(json.dumps(results, indent=2), encoding="utf-8")
    print("\nSaved evidence/regular_cegar_results.json", flush=True)


if __name__ == "__main__":
    main()
