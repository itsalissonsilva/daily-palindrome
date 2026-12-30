"""Exact Eulerian-Flow MILP Multiset-Permutation Attack on actual 196 orbit rows (t >= 1999).

For any folded word w = (p_0, ..., p_{m-1}, C) and any target DFA B_k = T^{-k}(F):
  There exists a permutation pi of the interior mirror sums (optionally fixing the outer `k_out` pairs)
  such that pi(w) in B_k  <==>  there exists a connected Eulerian trail in B_k from `start_q` to `can_end`
  whose symbol counts match the multiset of remaining mirror sums!
Solved EXACTLY via HiGHS MILP + lazy subtour elimination + Hierholzer's algorithm.
  - SAT  -> concrete verified integer permutation of x_t that hits F in k steps (palindrome in k+1 steps!).
  - UNSAT -> exact mathematical proof that NO permutation of x_t's mirror sums lies in B_k!
"""

from __future__ import annotations

from collections import Counter, defaultdict, deque
import json
from pathlib import Path
import time
from typing import Dict, List, Optional, Sequence, Set, Tuple

import numpy as np
from scipy.optimize import LinearConstraint, milp
from scipy.sparse import lil_matrix

from folded_automata import (
    DFA,
    EVEN_SYM,
    FoldedTransducer,
    decode_one_int,
    dfa_F,
    encode_int,
    format_word,
    orbit_196_list,
    preimage_dfa,
    step_int,
)


def solve_permutation_eulerian_milp(
    word: Tuple[int, ...],
    target_dfa: DFA,
    preserve_outer: int = 0,
    max_subtour_rounds: int = 25,
    time_limit_s: float = 30.0,
) -> Dict[str, object]:
    """Exact decision procedure for whether an interior permutation of `word` lies in `target_dfa`."""
    t0 = time.perf_counter()
    center = word[-1]
    fixed_prefix = word[:preserve_outer]
    pool = list(word[preserve_outer:-1])
    total_len = len(pool)
    counts = [0] * 19
    for p in pool:
        counts[p] += 1

    n = target_dfa.num_states
    trans = target_dfa.transitions
    start_q = target_dfa.start
    for s in fixed_prefix:
        start_q = trans[start_q][s]

    can_end = {q for q in range(n) if trans[q][center] in target_dfa.accept}
    if not can_end:
        return {"status": "INFEASIBLE", "reason": "no_accepting_state_for_center", "elapsed_s": 0.0}

    # Prune to states reachable from start_q AND coreachable to can_end over interior symbols 0..18
    # (Note: at target_dfa.start when preserve_outer == 0, only p in 1..18 is legal, already enforced by target_dfa ⊆ W!)
    reach = {start_q}
    dq = deque([start_q])
    while dq:
        u = dq.popleft()
        p_min = 1 if (u == target_dfa.start and preserve_outer == 0) else 0
        for p in range(p_min, 19):
            v = trans[u][p]
            if v not in reach:
                reach.add(v)
                dq.append(v)

    rev: List[List[int]] = [[] for _ in range(n)]
    for u in reach:
        p_min = 1 if (u == target_dfa.start and preserve_outer == 0) else 0
        for p in range(p_min, 19):
            rev[trans[u][p]].append(u)

    coreach = can_end & reach
    dq2 = deque(coreach)
    while dq2:
        v = dq2.popleft()
        for u in rev[v]:
            if u not in coreach:
                coreach.add(u)
                dq2.append(u)

    if start_q not in coreach:
        return {"status": "INFEASIBLE", "reason": "start_not_coreachable", "elapsed_s": 0.0}

    active_states = sorted(coreach)
    st_idx = {u: i for i, u in enumerate(active_states)}
    end_states = sorted(can_end & coreach)

    # Active edges (u, p, v) where counts[p] > 0
    edges: List[Tuple[int, int, int]] = []
    out_edges: Dict[int, List[int]] = defaultdict(list)
    in_edges: Dict[int, List[int]] = defaultdict(list)
    sym_edges: Dict[int, List[int]] = defaultdict(list)

    for u in active_states:
        p_min = 1 if (u == target_dfa.start and preserve_outer == 0) else 0
        row = trans[u]
        for p in range(p_min, 19):
            if counts[p] == 0:
                continue
            v = row[p]
            if v in coreach:
                eid = len(edges)
                edges.append((u, p, v))
                out_edges[u].append(eid)
                in_edges[v].append(eid)
                sym_edges[p].append(eid)

    for p in range(19):
        if counts[p] > 0 and not sym_edges[p]:
            return {"status": "INFEASIBLE", "reason": f"symbol_{p}_unavailable", "elapsed_s": 0.0}

    num_edges = len(edges)
    num_ends = len(end_states)
    end_to_z = {u: num_edges + i for i, u in enumerate(end_states)}

    # Lazy subtour elimination cuts: each cut adds 1 binary indicator variable y_S
    # representing whether any edge inside disconnected component S is used.
    subtour_cuts: List[Set[int]] = []

    for rnd in range(1, max_subtour_rounds + 1):
        num_cuts = len(subtour_cuts)
        var_count = num_edges + num_ends + num_cuts
        rows_data: List[Tuple[List[Tuple[int, float]], float, float]] = []

        # 1. Exact multiset count for every symbol p
        for p in range(19):
            if counts[p] > 0:
                rows_data.append(([(eid, 1.0) for eid in sym_edges[p]], float(counts[p]), float(counts[p])))

        # 2. Exactly one end state selected
        rows_data.append(([(num_edges + i, 1.0) for i in range(num_ends)], 1.0, 1.0))

        # 3. Flow conservation at every active state u
        for u in active_states:
            terms: Dict[int, float] = defaultdict(float)
            for eid in out_edges[u]:
                terms[eid] += 1.0
            for eid in in_edges[u]:
                terms[eid] -= 1.0
            if u in end_to_z:
                terms[end_to_z[u]] += 1.0
            rhs = 1.0 if u == start_q else 0.0
            rows_data.append((list(terms.items()), rhs, rhs))

        # 4. Lazy subtour elimination cuts: if any internal edge of S is used (y_S = 1),
        #    at least one edge must enter S from outside S!
        for ci, comp in enumerate(subtour_cuts):
            y_var = num_edges + num_ends + ci
            internal_eids = [eid for eid, (u, _, v) in enumerate(edges) if u in comp and v in comp]
            entering_eids = [eid for eid, (u, _, v) in enumerate(edges) if u not in comp and v in comp]
            # sum_{internal} f_e <= total_len * y_S
            rows_data.append(([(eid, 1.0) for eid in internal_eids] + [(y_var, -float(total_len))], -np.inf, 0.0))
            # sum_{entering} f_e >= y_S
            rows_data.append(([(eid, 1.0) for eid in entering_eids] + [(y_var, -1.0)], 0.0, np.inf))

        m = len(rows_data)
        A = lil_matrix((m, var_count), dtype=np.float64)
        lbs = np.empty(m, dtype=np.float64)
        ubs = np.empty(m, dtype=np.float64)
        for ri, (terms, lb, ub) in enumerate(rows_data):
            for col, val in terms:
                if val != 0.0:
                    A[ri, col] = A[ri, col] + val
            lbs[ri] = lb
            ubs[ri] = ub

        ub_vars = np.array(
            [float(counts[edges[eid][1]]) for eid in range(num_edges)] + [1.0] * (num_ends + num_cuts),
            dtype=np.float64,
        )
        res = milp(
            c=np.zeros(var_count, dtype=np.float64),
            integrality=np.ones(var_count, dtype=np.int8),
            bounds=(np.zeros(var_count), ub_vars),
            constraints=LinearConstraint(A.tocsc(), lbs, ubs),
            options={"time_limit": time_limit_s, "presolve": True},
        )
        if res.status == 2:
            return {
                "status": "INFEASIBLE",
                "rounds": rnd,
                "active_states": len(active_states),
                "active_edges": num_edges,
                "elapsed_s": round(time.perf_counter() - t0, 3),
            }
        if res.status != 0 or res.x is None:
            return {
                "status": "TIMEOUT",
                "rounds": rnd,
                "message": str(res.message),
                "elapsed_s": round(time.perf_counter() - t0, 3),
            }

        sol = np.rint(res.x).astype(int)
        # Build multigraph of used edges
        used_adj: Dict[int, List[Tuple[int, int]]] = defaultdict(list)  # u -> [(p, v), ...]
        used_nodes: Set[int] = {start_q}
        for eid, (u, p, v) in enumerate(edges):
            mult = int(sol[eid])
            if mult > 0:
                used_nodes.add(u)
                used_nodes.add(v)
                for _ in range(mult):
                    used_adj[u].append((p, v))

        # Check reachability from start_q in the directed used multigraph
        seen = {start_q}
        q = deque([start_q])
        while q:
            u = q.popleft()
            for _, v in used_adj[u]:
                if v not in seen:
                    seen.add(v)
                    q.append(v)

        disconnected = used_nodes - seen
        if not disconnected:
            # Connected Eulerian trail! Extract exact sequence via Hierholzer's algorithm!
            stack_nodes = [start_q]
            stack_syms: List[int] = []
            trail_syms: List[int] = []
            while stack_nodes:
                u = stack_nodes[-1]
                if used_adj[u]:
                    p, v = used_adj[u].pop()
                    stack_nodes.append(v)
                    stack_syms.append(p)
                else:
                    stack_nodes.pop()
                    if stack_syms:
                        trail_syms.append(stack_syms.pop())
            trail_syms.reverse()
            assert len(trail_syms) == total_len
            perm_word = fixed_prefix + tuple(trail_syms) + (center,)
            assert target_dfa.accepts(perm_word), "Hierholzer trail not accepted!"
            assert Counter(perm_word[:-1]) == Counter(word[:-1]), "Multiset mismatch!"
            return {
                "status": "FOUND",
                "rounds": rnd,
                "active_states": len(active_states),
                "active_edges": num_edges,
                "permuted_word": perm_word,
                "elapsed_s": round(time.perf_counter() - t0, 3),
            }

        # Add subtour cut for each weakly connected component of `disconnected`
        undir: Dict[int, Set[int]] = defaultdict(set)
        for u in disconnected:
            for _, v in used_adj[u]:
                if v in disconnected:
                    undir[u].add(v)
                    undir[v].add(u)
        visited_d: Set[int] = set()
        for node in disconnected:
            if node in visited_d:
                continue
            comp: Set[int] = {node}
            qq = deque([node])
            visited_d.add(node)
            while qq:
                x = qq.popleft()
                for y in undir[x]:
                    if y not in visited_d:
                        visited_d.add(y)
                        comp.add(y)
                        qq.append(y)
            subtour_cuts.append(comp)

    return {"status": "MAX_SUBTOUR_ROUNDS", "rounds": max_subtour_rounds, "elapsed_s": round(time.perf_counter() - t0, 3)}


def decode_int_matching_mod11(word: Tuple[int, ...], target_mod11: int = 0) -> Optional[int]:
    """For an even-width folded word, construct a positive integer n with encode_int(n) == word
    AND n ≡ target_mod11 (mod 11) (by adjusting digit splits d_i + d_{W-1-i} = p_i without changing p_i!)."""
    if word[-1] != EVEN_SYM:
        n = decode_one_int(word)
        return n if n % 11 == target_mod11 else None
    m = len(word) - 1
    high = [0] * m
    low = [0] * m
    for i in range(m):
        pi = word[i]
        high[i] = min(9, pi)
        low[i] = pi - high[i]
    # Current residue mod 11:
    # n = sum_{i=0}^{m-1} (low[i] * 10^i + high[i] * 10^{2m-1-i})
    #   ≡ sum_{i=0}^{m-1} (-1)^i * (low[i] - high[i]) (mod 11)
    # Increasing low[i] by 1 and decreasing high[i] by 1 changes n mod 11 by 2 * (-1)^i (mod 11).
    # We can apply any small adjustment across positions i >= 1 where high[i] > 0 and low[i] < 9.
    def cur_mod11() -> int:
        tot = 0
        for i in range(m):
            sgn = 1 if i % 2 == 0 else -1
            tot += sgn * (low[i] - high[i])
        return tot % 11

    # Greedily step toward target_mod11 (at most 10 steps needed since gcd(2, 11) = 1!)
    rem = (target_mod11 - cur_mod11()) % 11
    # Need `steps` moves of +2 (mod 11) at even i (or -2 at odd i)
    steps_needed = (rem * 6) % 11  # since 2 * 6 = 12 ≡ 1 (mod 11)
    if steps_needed > 0:
        for i in range(1, m):
            if steps_needed == 0:
                break
            if i % 2 == 0:
                # Can increase low[i] & decrease high[i] by up to min(high[i], 9 - low[i])
                cap = min(high[i], 9 - low[i])
                take = min(cap, steps_needed)
                low[i] += take
                high[i] -= take
                steps_needed -= take
        # If still needed, also allow decreasing low[i] & increasing high[i] at odd i
        for i in range(1, m):
            if steps_needed == 0:
                break
            if i % 2 == 1:
                cap = min(low[i], 9 - high[i])
                take = min(cap, steps_needed)
                low[i] -= take
                high[i] += take
                steps_needed -= take

    if cur_mod11() != target_mod11:
        return None
    digits_msd = high + low[::-1]
    n = int("".join(str(d) for d in digits_msd))
    assert encode_int(n) == word and n % 11 == target_mod11
    return n


def main() -> None:
    t0 = time.perf_counter()
    T = FoldedTransducer()
    F = dfa_F()
    ev_dir = Path(__file__).resolve().parent.parent / "evidence"
    ev_dir.mkdir(parents=True, exist_ok=True)
    out_path = ev_dir / "permutation_nogo.json"

    b1_path = ev_dir / "dfa_B1.json"
    B1 = DFA.from_dict(json.loads(b1_path.read_text(encoding="utf-8"))) if b1_path.exists() else preimage_dfa(T, F)
    b2_path = ev_dir / "dfa_B2.json"
    B2 = DFA.from_dict(json.loads(b2_path.read_text(encoding="utf-8"))) if b2_path.exists() else preimage_dfa(T, B1)
    print(f"Loaded B_1 ({B1.num_states} st) and B_2 ({B2.num_states} st)")

    xs = orbit_196_list(2030)
    results: Dict[str, object] = {"B1_scan_1999_2025": [], "B2_on_B1_infeasible": [], "early_orbit_1_24": []}

    print("\n=== 1. Exact Eulerian-Flow MILP: Permutations of x_t (t=1999..2025) into B_1 = T^{-1}(F) ===")
    b1_hits = 0
    b1_infeasible_ts: List[int] = []
    for t in range(1999, 2026):
        w = encode_int(xs[t])
        r = solve_permutation_eulerian_milp(w, B1, preserve_outer=0, time_limit_s=15.0)
        rec: Dict[str, object] = {
            "t": t,
            "width": len(str(xs[t])),
            "sum_pairs": sum(w[:-1]),
            "x_mod99": xs[t] % 99,
            "status": r["status"],
            "rounds": r.get("rounds"),
            "elapsed_s": r["elapsed_s"],
        }
        if r["status"] == "FOUND":
            pw = r["permuted_word"]
            max_out = 0
            best_pw = pw
            for k_out in (1, 2, 4, 8):
                rk = solve_permutation_eulerian_milp(w, B1, preserve_outer=k_out, time_limit_s=8.0)
                if rk["status"] == "FOUND":
                    max_out = k_out
                    best_pw = rk["permuted_word"]
                else:
                    break
            # Decode matching mod 99 if even width!
            n_best = decode_int_matching_mod11(best_pw, 0) if best_pw[-1] == EVEN_SYM else decode_one_int(best_pw)
            if n_best is None:
                n_best = decode_one_int(best_pw)
            n1 = step_int(n_best)
            n2 = step_int(n1)
            assert encode_int(n_best) == best_pw
            assert F.accepts(encode_int(n1))
            assert str(n2) == str(n2)[::-1]
            rec["max_preserved_outer_pairs"] = max_out
            rec["witness_mod99"] = n_best % 99
            rec["exact_mod99_match"] = (n_best % 99) == (xs[t] % 99)
            rec["step2_palindrome_prefix20"] = str(n2)[:20]
            if t in (1999, 2006):
                rec["permuted_word"] = list(best_pw)
                rec["witness_int_str"] = str(n_best)
            b1_hits += 1
            print(
                f"  t={t} (W={rec['width']}, sum={rec['sum_pairs']}): FOUND in B_1 ({r['elapsed_s']}s, "
                f"max_outer={max_out}, mod99_match={rec['exact_mod99_match']}) -> 1-step F -> 2-step PALINDROME!",
                flush=True,
            )
        else:
            b1_infeasible_ts.append(t)
            print(f"  t={t} (W={rec['width']}, sum={rec['sum_pairs']}): {r['status']} in B_1 ({r['elapsed_s']}s)", flush=True)
        results["B1_scan_1999_2025"].append(rec)

    print(f"\nSummary B_1 (t=1999..2025): {b1_hits}/27 rows have exact permutations in T^-1(F)!")
    out_path.write_text(json.dumps(results, indent=2), encoding="utf-8")

    print(f"\n=== 2. Testing B_2 on B_1-infeasible rows {b1_infeasible_ts} (capped 15s / 5 rounds) ===")
    for t in b1_infeasible_ts:
        w = encode_int(xs[t])
        r = solve_permutation_eulerian_milp(w, B2, preserve_outer=0, max_subtour_rounds=5, time_limit_s=15.0)
        rec2: Dict[str, object] = {"t": t, "width": len(str(xs[t])), "status": r["status"], "elapsed_s": r["elapsed_s"]}
        if r["status"] == "FOUND":
            pw = r["permuted_word"]
            n0 = decode_one_int(pw)
            n1 = step_int(n0)
            n2 = step_int(n1)
            n3 = step_int(n2)
            assert F.accepts(encode_int(n2)) and str(n3) == str(n3)[::-1]
            rec2["step2_in_F"] = True
            rec2["step3_is_palindrome"] = True
            rec2["step3_palindrome_prefix20"] = str(n3)[:20]
        print(f"  t={t} in B_2: {rec2}", flush=True)
        results["B2_on_B1_infeasible"].append(rec2)

    print("\n=== 3. Early Orbit t=1..24 Exact Permutation Check in B_1 / B_2 ===")
    for t in range(1, 25):
        wt = encode_int(xs[t])
        hit_rec: Dict[str, object] = {"t": t, "width": len(str(xs[t])), "depth_to_F": None}
        for depth, Bd in [(1, B1), (2, B2)]:
            r = solve_permutation_eulerian_milp(wt, Bd, preserve_outer=0, max_subtour_rounds=6, time_limit_s=8.0)
            if r["status"] == "FOUND":
                pw = r["permuted_word"]
                np_int = decode_one_int(pw)
                cur = np_int
                for _ in range(depth):
                    cur = step_int(cur)
                assert F.accepts(encode_int(cur))
                pal = step_int(cur)
                assert str(pal) == str(pal)[::-1]
                hit_rec["depth_to_F"] = depth
                hit_rec["permuted_word"] = format_word(pw)
                hit_rec["witness_int"] = np_int
                hit_rec["palindrome"] = pal
                break
        results["early_orbit_1_24"].append(hit_rec)
    early_hits = sum(1 for x in results["early_orbit_1_24"] if x["depth_to_F"] is not None)
    print(f"Early orbit t=1..24: {early_hits}/24 have exact mirror-sum permutations in B_1 ∪ B_2!")

    results["elapsed_s"] = round(time.perf_counter() - t0, 3)
    out_path.write_text(json.dumps(results, indent=2), encoding="utf-8")
    print(f"\nSaved exact Eulerian permutation evidence to {out_path} in {results['elapsed_s']}s")


if __name__ == "__main__":
    main()
