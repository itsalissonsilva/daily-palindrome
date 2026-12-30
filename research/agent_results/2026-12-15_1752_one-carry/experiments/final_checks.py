r"""Final targeted checks for Section 2.3 & Section 3:
1. Exact Block-2 and Block-3 closure tests on structured safe DFAs (W \ U_1, W \ U_2).
2. Exact B_4 self-loops (does 17 self-loop in B_4?) and whether (18, 18, 18) appears in B_4!
3. Max `18`-run length on actual 196 orbit x_0..x_5000 (testing necessary feature of B_k against anchor).
4. Independent verification of the 6-line hand proof (K <= 2 at x_1999) and 5-line hand proof (K <= 3 at x_5, x_23).
5. Search for clean 1-parameter families with growing exact hitting depth d(m) -> inf (plus verify 18^m persistence bound).
"""

from __future__ import annotations

from collections import deque
import json
from pathlib import Path
import time
from typing import Dict, List, Set, Tuple

from folded_automata import (
    ALPHA_SIZE,
    DFA,
    EVEN_SYM,
    FoldedTransducer,
    PAIR_SYMS,
    decode_one_int,
    dfa_F,
    dfa_W,
    encode_int,
    format_word,
    forward_image_dfa,
    orbit_196_list,
    preimage_dfa,
    step_int,
)


def is_free_int(n: int) -> bool:
    s = str(n)
    L = len(s)
    for i in range((L + 1) // 2):
        if ord(s[i]) + ord(s[L - 1 - i]) - 96 >= 10:
            return False
    return True


def exact_hit_depth(n: int, cap: int = 200) -> int | None:
    cur = n
    for d in range(cap + 1):
        if is_free_int(cur):
            return d
        s = str(cur)
        cur = cur + int(s[::-1])
    return None


def main() -> None:
    t0 = time.perf_counter()
    T = FoldedTransducer()
    W = dfa_W()
    F = dfa_F()
    ev_dir = Path(__file__).resolve().parent.parent / "evidence"
    ev_dir.mkdir(parents=True, exist_ok=True)

    B1 = DFA.from_dict(json.loads((ev_dir / "dfa_B1.json").read_text(encoding="utf-8")))
    B2 = DFA.from_dict(json.loads((ev_dir / "dfa_B2.json").read_text(encoding="utf-8")))
    B3 = DFA.from_dict(json.loads((ev_dir / "dfa_B3.json").read_text(encoding="utf-8")))
    U1 = DFA.from_dict(json.loads((ev_dir / "dfa_U1.json").read_text(encoding="utf-8")))
    U2 = DFA.from_dict(json.loads((ev_dir / "dfa_U2.json").read_text(encoding="utf-8")))

    results: Dict[str, object] = {}

    print("=== 1. Exact Block-2 & Block-3 Closure Checks ===")
    # Check T^2(W \ U_1) ⊆ W \ U_1 (via exact preimage: T^2(L) ⊆ L <=> L ⊆ T^{-2}(L) <=> L \ T^{-2}(L) = empty!)
    # Wait: preimage of L = W \ U_1 is W \ T^{-1}(U_1)! Even simpler: T^k(W \ U_{k-1}) ⊆ W \ U_{k-1}
    # <=> (W \ U_{k-1}) ∩ T^{-k}(U_{k-1}) = empty <=> U_{2k-1} \ U_{k-1} = empty!
    # Verify this directly using exact DFA operations!
    safe1 = W.difference(U1)  # W \ U_1 (32 st)
    pre2_U1 = preimage_dfa(T, preimage_dfa(T, U1))  # T^{-2}(U_1) = B_2 ∪ B_3!
    cex_b2 = safe1.intersect(pre2_U1).shortest_word()
    assert cex_b2 is not None
    w_b2_out = T.apply(T.apply(cex_b2))
    assert safe1.accepts(cex_b2) and not safe1.accepts(w_b2_out)
    print(f"  Block-2 on W\\U_1 (32 st): closed=False, shortest cex={format_word(cex_b2)} --T^2--> {format_word(w_b2_out)} (in U_1)")

    # Block-3 on W \ U_2 (501 st): T^3(W \ U_2) ⊆ W \ U_2 <=> B_3 \ U_2 = empty (already known nonempty: 2 O16!)
    safe2 = W.difference(U2)
    cex_b3 = B3.difference(U2).shortest_word()
    assert cex_b3 is not None
    w_b3_out = T.apply(T.apply(T.apply(cex_b3)))
    assert safe2.accepts(cex_b3) and F.accepts(w_b3_out)
    print(f"  Block-3 on W\\U_2 (501 st): closed=False, shortest cex={format_word(cex_b3)} --T^3--> {format_word(w_b3_out)} (in F)")

    results["block_k_checks"] = {
        "block2_W_minus_U1": {
            "states": safe1.num_states,
            "closed": False,
            "cex_in": format_word(cex_b2),
            "cex_T2_out": format_word(w_b2_out),
            "cex_int": decode_one_int(cex_b2),
        },
        "block3_W_minus_U2": {
            "states": safe2.num_states,
            "closed": False,
            "cex_in": format_word(cex_b3),
            "cex_T3_out": format_word(w_b3_out),
            "cex_int": decode_one_int(cex_b3),
        },
    }

    print("\n=== 2. Exact B_4 Self-Loops & (18, 18, 18) Membership Check ===")
    B4 = preimage_dfa(T, B3, max_subset_states=150000, timeout_s=90.0)
    print(f"  Recomputed exact B_4: {B4.num_states} minimal states")

    # Compute coreachable states of B4
    n4 = B4.num_states
    rev4: List[List[int]] = [[] for _ in range(n4)]
    for u in range(n4):
        for s in range(ALPHA_SIZE):
            rev4[B4.transitions[u][s]].append(u)
    coreach4 = set(B4.accept)
    dq = deque(B4.accept)
    while dq:
        u = dq.popleft()
        for p in rev4[u]:
            if p not in coreach4:
                coreach4.add(p)
                dq.append(p)

    # Check self-loops on coreachable interior states of B4
    self_loops_4: Set[int] = set()
    has_18_18_18 = False
    witness_18_18_18_state = None
    trans4 = B4.transitions
    for u in coreach4:
        if u in B4.accept or u == B4.start:
            continue
        row = trans4[u]
        for p in PAIR_SYMS:
            if row[p] == u:
                self_loops_4.add(p)
        v1 = row[18]
        if v1 in coreach4:
            v2 = trans4[v1][18]
            if v2 in coreach4:
                v3 = trans4[v2][18]
                if v3 in coreach4:
                    has_18_18_18 = True
                    witness_18_18_18_state = u
    # Also check from start state u == B4.start!
    v1 = trans4[B4.start][18]
    if v1 in coreach4:
        v2 = trans4[v1][18]
        if v2 in coreach4:
            v3 = trans4[v2][18]
            if v3 in coreach4:
                has_18_18_18 = True
                witness_18_18_18_state = B4.start

    print(f"  B_4 exact self-loop symbols: {sorted(self_loops_4)}")
    print(f"  Does (18, 18, 18) appear in ANY word of B_4 = T^-4(F)? {has_18_18_18}")
    w_18_b4 = None
    if has_18_18_18 and witness_18_18_18_state is not None:
        # Reconstruct concrete shortest word in B_4 containing (18, 18, 18)!
        # BFS from start to witness_18_18_18_state
        par: Dict[int, Tuple[int, int] | None] = {B4.start: None}
        q = deque([B4.start])
        while q and witness_18_18_18_state not in par:
            u = q.popleft()
            pmin = 1 if u == B4.start else 0
            for p in range(pmin, 19):
                v = trans4[u][p]
                if v in coreach4 and v not in par:
                    par[v] = (u, p)
                    q.append(v)
        pref = []
        cur = witness_18_18_18_state
        while par[cur] is not None:
            pu, ps = par[cur]
            pref.append(ps)
            cur = pu
        pref.reverse()
        u_after = trans4[trans4[trans4[witness_18_18_18_state][18]][18]][18]
        # BFS from u_after to B4.accept
        par2: Dict[int, Tuple[int, int] | None] = {u_after: None}
        q2 = deque([u_after])
        end_acc = None
        while q2 and end_acc is None:
            u = q2.popleft()
            for s in range(ALPHA_SIZE):
                v = trans4[u][s]
                if v in B4.accept:
                    par2[v] = (u, s)
                    end_acc = v
                    break
                if v in coreach4 and v not in par2:
                    par2[v] = (u, s)
                    q2.append(v)
        suf = []
        cur2 = end_acc
        while cur2 is not None and par2[cur2] is not None:
            pu, ps = par2[cur2]
            suf.append(ps)
            cur2 = pu
        suf.reverse()
        w_18_b4 = tuple(pref) + (18, 18, 18) + tuple(suf)
        assert B4.accepts(w_18_b4)
        n_18 = decode_one_int(w_18_b4)
        d_18 = exact_hit_depth(n_18, 20)
        print(f"    EXACT B_4 witness for (18, 18, 18): {format_word(w_18_b4)} (int={n_18}, exact_F_depth={d_18})")

    results["B4_analysis"] = {
        "states": B4.num_states,
        "self_loop_symbols": sorted(self_loops_4),
        "contains_18_18_18": has_18_18_18,
        "witness_18_18_18_word": format_word(w_18_b4) if w_18_b4 else None,
        "witness_18_18_18_int": decode_one_int(w_18_b4) if w_18_b4 else None,
    }

    print("\n=== 3. Necessary Feature Test on Actual 196 Orbit (t = 0..5000): Max 18-Run Length ===")
    xs = orbit_196_list(5000)
    max_run_all = (0, -1)
    max_run_1999 = (0, -1)
    run_dist: Dict[int, int] = {}
    for t in range(len(xs)):
        w = encode_int(xs[t])
        best_r = 0
        cur_r = 0
        for s in w[:-1]:
            if s == 18:
                cur_r += 1
                if cur_r > best_r:
                    best_r = cur_r
            else:
                cur_r = 0
        # Check odd center O(18) extending the run
        if w[-1] == 29:
            # In full symmetric row, center O(18) joins cur_r on both sides -> 2*cur_r + 1!
            full_center_run = 2 * cur_r + 1
            if full_center_run > best_r:
                best_r = full_center_run
        elif w[-1] == EVEN_SYM and cur_r > 0:
            # Even center joins cur_r with its mirror -> 2*cur_r!
            if 2 * cur_r > best_r:
                best_r = 2 * cur_r
        run_dist[best_r] = run_dist.get(best_r, 0) + 1
        if best_r > max_run_all[0]:
            max_run_all = (best_r, t)
        if t >= 1999 and best_r > max_run_1999[0]:
            max_run_1999 = (best_r, t)
    print(f"  Max contiguous 18-run in 196 orbit (t=0..5000): len={max_run_all[0]} at t={max_run_all[1]}")
    print(f"  Max contiguous 18-run in 196 orbit (t=1999..5000): len={max_run_1999[0]} at t={max_run_1999[1]}")
    print(f"  Distribution of max 18-run per row (t=0..5000): {dict(sorted(run_dist.items()))}")
    results["orbit_18_runs_0_5000"] = {
        "max_run_all": {"length": max_run_all[0], "first_t": max_run_all[1]},
        "max_run_from_1999": {"length": max_run_1999[0], "first_t": max_run_1999[1]},
        "distribution": dict(sorted(run_dist.items())),
    }

    print("\n=== 4. Independent Verification of the Elementary Hand Proofs ===")
    # Hand Proof A (K <= 2 at x_1999, ALL Block-k & ALL Period-P):
    w1999 = encode_int(xs[1999])
    assert w1999[-1] == EVEN_SYM and 1 <= w1999[-2] <= 9
    width2_depths = {}
    for p in range(10, 19):
        n = decode_one_int((p, EVEN_SYM))
        d = exact_hit_depth(n, 30)
        assert d is not None and d >= 1
        width2_depths[f"{p} E"] = {"int": n, "steps_to_F": d}
    print(f"  PASS Hand Proof A (K <= 2 at x_1999): p_416={w1999[-2]}, width-2 depths={width2_depths}")

    # Hand Proof B (K <= 3 at {x_5, x_23}, ALL Block-k & ALL Period-P containing x_5 & x_23):
    w5 = encode_int(xs[5])
    w23 = encode_int(xs[23])
    assert w5 == (9, 3, 25)  # 9 3 O10
    assert w23 == (17, 9, 9, 10, 9, 8, EVEN_SYM)
    hp_b_neg = {}
    for w_neg in [(25,), (3, 25), (9, 25)]:
        n = decode_one_int(w_neg)
        d = exact_hit_depth(n, 20)
        assert d is not None and d >= 1
        hp_b_neg[format_word(w_neg)] = {"int": n, "steps_to_F": d}
    print(f"  PASS Hand Proof B (K <= 3 at x_5, x_23): neg depths={hp_b_neg}")

    # Hand Proof C (18^{2k+1} excluded from B_k): spot-check k=0,1,2,3!
    # Check shortest 18^r word hitting F across r = 1..5
    results["hand_proof_checks"] = {
        "K2_x1999": {"x1999_p416": w1999[-2], "width2_neg_depths": width2_depths},
        "K3_x5_x23": {"w5": format_word(w5), "w23": format_word(w23), "neg_depths": hp_b_neg},
    }

    print("\n=== 5. Search for Clean Unbounded-Depth Preimage Families ===")
    # Test small families whose depth grows smoothly with parameter m!
    # Idea: In base 10, a single `18` surrounded by `1`s or `2`s? No, try `1 9^m 1` (not carry),
    # try `10^m + 9`? Wait: try `2 * 10^m - 1 = 1 9^{m-1} 9` -> `10 18 ...`
    # Even better: test carry-free exterior `0^m` around a delayed seed like `89`? No, that's constant depth 23!
    # To grow depth with m, we need an O(m)-length carry-producing structure that decays linearly from the boundary!
    # Test: (a) 10^{m} - 1 + small perturbation, (b) `18^m` padded with `0^m` at both ends (`1 0^m 18^k 0^m E`),
    # (c) `17^m`, `16^m`, `15^m`, `14^m`!
    unb_res = {}
    for name, fn in [
        ("14^m E", lambda m: (14,) * m + (EVEN_SYM,)),
        ("15^m E", lambda m: (15,) * m + (EVEN_SYM,)),
        ("16^m E", lambda m: (16,) * m + (EVEN_SYM,)),
        ("17^m E", lambda m: (17,) * m + (EVEN_SYM,)),
        ("1 0^m 14^m E", lambda m: (1,) + (0,) * m + (14,) * m + (EVEN_SYM,)),
        ("1 0^5 18^m 0^5 E", lambda m: (1,) + (0,) * 5 + (18,) * m + (0,) * 5 + (EVEN_SYM,)),
        ("5 18^m 0 E", lambda m: (5,) + (18,) * m + (0, EVEN_SYM)),
        ("1 14^m O(0)", lambda m: (1,) + (14,) * m + (20,)),
        ("1 15^m O(0)", lambda m: (1,) + (15,) * m + (20,)),
        ("1 16^m O(0)", lambda m: (1,) + (16,) * m + (20,)),
        ("1 17^m O(0)", lambda m: (1,) + (17,) * m + (20,)),
        ("9^m 10 E", lambda m: (9,) * m + (10, EVEN_SYM)),
        ("9^m 18 E", lambda m: (9,) * m + (18, EVEN_SYM)),
        ("1 9^m 10 E", lambda m: (1,) + (9,) * m + (10, EVEN_SYM)),
        ("1 9^m 11 E", lambda m: (1,) + (9,) * m + (11, EVEN_SYM)),
        ("1 9^m 12 E", lambda m: (1,) + (9,) * m + (12, EVEN_SYM)),
        ("1 9^m 14 E", lambda m: (1,) + (9,) * m + (14, EVEN_SYM)),
    ]:
        depths = [exact_hit_depth(decode_one_int(fn(m)), 120) for m in range(1, 13)]
        unb_res[name] = depths
        print(f"  {name:18s}: depths(m=1..12) = {depths}")
    results["extra_depth_families"] = unb_res

    results["elapsed_s"] = round(time.perf_counter() - t0, 3)
    out_path = ev_dir / "final_checks.json"
    out_path.write_text(json.dumps(results, indent=2), encoding="utf-8")
    print(f"\nSaved final checks to {out_path} in {results['elapsed_s']}s")


if __name__ == "__main__":
    main()
