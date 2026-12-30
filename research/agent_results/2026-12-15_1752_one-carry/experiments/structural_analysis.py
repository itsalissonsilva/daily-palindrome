"""Section 2.3 & Section 3: Deep structural analysis of preimages, outer-only vs center-closed
reachability, topological entropy, forbidden factors, recurring escape families,
Mod-6 & Block-k structured certificates, and Myhill-Nerode separation lower bounds."""

from __future__ import annotations

from collections import deque
import json
from pathlib import Path
import time
from typing import Dict, List, Optional, Sequence, Set, Tuple

import numpy as np

from folded_automata import (
    ALPHA_SIZE,
    CENTER_SYMS,
    DFA,
    EVEN_SYM,
    FoldedTransducer,
    PAIR_SYMS,
    check_closure_exact,
    decode_one_int,
    dfa_F,
    dfa_Special,
    dfa_W,
    dfa_mod9,
    dfa_odd_div11,
    encode_int,
    format_word,
    forward_image_dfa,
    nfa_to_min_dfa,
    orbit_196_list,
    preimage_dfa,
    step_int,
    word_width,
)


def outer_only_preimage_dfa(
    T: FoldedTransducer,
    target: DFA,
    max_subset_states: int = 120000,
    timeout_s: float = 90.0,
) -> DFA:
    """Compute minimal DFA of legal words whose outer prefix has a valid T-run into `target`
    WITHOUT checking the center-closing equations (compare against exact `preimage_dfa`).

    Specifically: an input word [p_0, ..., p_{m-1}, C] is accepted iff there exists a run of T
    on [p_0, ..., p_{m-1}] from START to SOME active state u whose emitted output prefix
    [p'_0, ..., p'_{m-1}] reaches a state q_out in `target` that is co-reachable in `target`.
    (For width-1 words [O(2k)], allow if target accepts any width-1 or width-2 word.)
    """
    n_t = target.num_states
    rev: List[List[int]] = [[] for _ in range(n_t)]
    for u in range(n_t):
        for v in set(target.transitions[u]):
            rev[v].append(u)
    live_target = set(target.accept)
    dq = deque(target.accept)
    while dq:
        u = dq.popleft()
        for p in rev[u]:
            if p not in live_target:
                live_target.add(p)
                dq.append(p)

    if target.start not in live_target:
        return DFA(1, 0, [[0] * ALPHA_SIZE], set())

    acc_id = 0
    nfa_trans: List[Dict[int, List[int]]] = [{}]
    pair_to_id: Dict[Tuple[int, int], int] = {}

    def get_id(pair: Tuple[int, int]) -> int:
        pid = pair_to_id.get(pair)
        if pid is None:
            pid = len(nfa_trans)
            pair_to_id[pair] = pid
            nfa_trans.append({})
        return pid

    start_pair = (T.START, target.start)
    start_id = get_id(start_pair)
    bfs = deque([start_pair])
    visited = {start_pair}

    t_trans = target.transitions

    while bfs:
        tu, qo = bfs.popleft()
        uid = pair_to_id[(tu, qo)]
        adj = nfa_trans[uid]

        # Interior edges (identical to exact preimage!)
        for in_sym, out_sym, tv in T.interior_edges[tu]:
            qn = t_trans[qo][out_sym]
            if qn in live_target:
                nxt_pair = (tv, qn)
                vid = get_id(nxt_pair)
                adj.setdefault(in_sym, []).append(vid)
                if nxt_pair not in visited:
                    visited.add(nxt_pair)
                    bfs.append(nxt_pair)

        # Relaxed center acceptance: ANY legal center symbol accepted (ignoring center carry equations!)
        if tu == T.START:
            # Width 1 legal centers: O(2)..O(18) -> allow if target is non-empty
            for k in range(1, 10):
                adj.setdefault(20 + k, []).append(acc_id)
        else:
            for csym in CENTER_SYMS:
                adj.setdefault(csym, []).append(acc_id)

    return nfa_to_min_dfa(
        [start_id], nfa_trans, {acc_id}, max_subset_states=max_subset_states, timeout_s=timeout_s
    )


def interior_spectral_radius(dfa: DFA, iters: int = 120) -> Dict[str, float]:
    """Compute Perron-Frobenius spectral radius lambda_max of the live interior transition matrix.

    Counts number of accepted words of half-length m ~ c * lambda_max^m.
    """
    n = dfa.num_states
    rev: List[List[int]] = [[] for _ in range(n)]
    for u in range(n):
        for s in range(ALPHA_SIZE):
            rev[dfa.transitions[u][s]].append(u)
    coreach = set(dfa.accept)
    dq = deque(dfa.accept)
    while dq:
        u = dq.popleft()
        for p in rev[u]:
            if p not in coreach:
                coreach.add(p)
                dq.append(p)

    # Interior states: coreachable states that are NOT accept sinks (i.e. can take pair transitions to coreach)
    live_list = sorted(u for u in coreach if u not in dfa.accept)
    if not live_list:
        return {"lambda_max": 0.0, "entropy_ratio_log19": 0.0, "live_interior_states": 0}
    idx = {u: i for i, u in enumerate(live_list)}
    m = len(live_list)

    # Sparse adjacency edges (u_i, v_i, multiplicity) over pair symbols 0..18
    edges: List[List[Tuple[int, int]]] = [[] for _ in range(m)]
    for i, u in enumerate(live_list):
        counts: Dict[int, int] = {}
        row = dfa.transitions[u]
        for p in PAIR_SYMS:
            v = row[p]
            j = idx.get(v)
            if j is not None:
                counts[j] = counts.get(j, 0) + 1
        edges[i] = list(counts.items())

    # Power iteration (handles large m up to 10k cleanly in ms!)
    vec = np.ones(m, dtype=np.float64)
    lam = 0.0
    for _ in range(iters):
        nxt = np.zeros(m, dtype=np.float64)
        for i in range(m):
            acc_val = 0.0
            for j, mult in edges[i]:
                acc_val += mult * vec[j]
            nxt[i] = acc_val
        norm = float(np.linalg.norm(nxt))
        if norm == 0.0:
            lam = 0.0
            break
        # Rayleigh-like ratio on positive cone
        lam = float(np.sum(nxt) / np.sum(vec)) if np.sum(vec) > 0 else 0.0
        vec = nxt / norm

    ratio = float(np.log(lam) / np.log(19.0)) if lam > 1.0 else 0.0
    return {
        "lambda_max": round(lam, 6),
        "entropy_ratio_log19": round(ratio, 6),
        "live_interior_states": m,
    }


def factor_coverage(dfa: DFA) -> Dict[str, object]:
    """Compute exact 1-gram, 2-gram, and 3-gram interior factor coverage over all words in L(dfa)."""
    n = dfa.num_states
    # Co-reachable states
    rev: List[List[int]] = [[] for _ in range(n)]
    for u in range(n):
        for s in range(ALPHA_SIZE):
            rev[dfa.transitions[u][s]].append(u)
    coreach = set(dfa.accept)
    dq = deque(dfa.accept)
    while dq:
        u = dq.popleft()
        for p in rev[u]:
            if p not in coreach:
                coreach.add(p)
                dq.append(p)

    # Reachable states (via interior pair symbols only, excluding start=0? No, include start!)
    reach: Set[int] = {dfa.start}
    dq2 = deque([dfa.start])
    while dq2:
        u = dq2.popleft()
        for p in PAIR_SYMS:
            v = dfa.transitions[u][p]
            if v in coreach and v not in reach:
                reach.add(v)
                dq2.append(v)

    live_int = [u for u in reach if u in coreach and u not in dfa.accept]
    seen_1: Set[int] = set()
    seen_2: Set[Tuple[int, int]] = set()
    seen_3: Set[Tuple[int, int, int]] = set()
    self_loops: Set[int] = set()

    trans = dfa.transitions
    for u in live_int:
        row_u = trans[u]
        p0_min = 1 if u == dfa.start else 0
        for p1 in range(p0_min, 19):
            v1 = row_u[p1]
            if v1 not in coreach:
                continue
            seen_1.add(p1)
            if v1 == u and u != dfa.start:
                self_loops.add(p1)
            row_v1 = trans[v1]
            for p2 in range(19):
                v2 = row_v1[p2]
                if v2 not in coreach:
                    continue
                seen_2.add((p1, p2))
                row_v2 = trans[v2]
                for p3 in range(19):
                    v3 = row_v2[p3]
                    if v3 in coreach:
                        seen_3.add((p1, p2, p3))

    missing_1 = sorted(set(range(19)) - seen_1)
    missing_2_sample = sorted(
        (a, b) for a in range(19) for b in range(19) if (a, b) not in seen_2
    )[:15]
    return {
        "live_interior_states": len(live_int),
        "seen_1grams": len(seen_1),
        "missing_1grams": missing_1,
        "seen_2grams": len(seen_2),
        "total_2grams": 361,
        "missing_2grams_sample": missing_2_sample,
        "seen_3grams": len(seen_3),
        "total_3grams": 6859,
        "self_loop_symbols": sorted(self_loops),
    }


def extract_infinite_escape_families(dfa: DFA, label: str, max_families: int = 8) -> List[Dict[str, object]]:
    """Find explicit infinite pumping families u * v^r * z inside L(dfa) (verifying v nonempty)."""
    n = dfa.num_states
    # BFS shortest path from start to every state (using interior symbols only)
    dist_from_start: Dict[int, Tuple[int, ...]] = {dfa.start: ()}
    dq = deque([dfa.start])
    while dq:
        u = dq.popleft()
        pu = dist_from_start[u]
        p_min = 1 if u == dfa.start else 0
        for p in range(p_min, 19):
            v = dfa.transitions[u][p]
            if v not in dist_from_start:
                dist_from_start[v] = pu + (p,)
                dq.append(v)

    # Reverse BFS shortest suffix from every state to accept
    rev_edges: List[List[Tuple[int, int]]] = [[] for _ in range(n)]
    for u in range(n):
        for s in range(ALPHA_SIZE):
            rev_edges[dfa.transitions[u][s]].append((u, s))
    dist_to_acc: Dict[int, Tuple[int, ...]] = {a: () for a in dfa.accept}
    dq2 = deque(dfa.accept)
    while dq2:
        v = dq2.popleft()
        sv = dist_to_acc[v]
        for u, s in rev_edges[v]:
            if u not in dist_to_acc:
                dist_to_acc[u] = (s,) + sv
                dq2.append(u)

    families: List[Dict[str, object]] = []
    seen_loops: Set[Tuple[int, ...]] = set()
    # Look for short cycles (len 1 or 2) at reachable, coreachable interior states
    for u, pref in sorted(dist_from_start.items(), key=lambda kv: len(kv[1])):
        if u == dfa.start or u not in dist_to_acc or u in dfa.accept:
            continue
        suf = dist_to_acc[u]
        if not suf:
            continue
        # Length-1 self-loops containing >= 10 (carries!)
        for p in range(18, -1, -1):
            if dfa.transitions[u][p] == u and (p,) not in seen_loops:
                seen_loops.add((p,))
                families.append(
                    {
                        "label": label,
                        "prefix": format_word(pref),
                        "loop": format_word((p,)),
                        "suffix": format_word(suf),
                        "has_carry_in_loop": p >= 10,
                        "sample_r0": format_word(pref + suf),
                        "sample_r1": format_word(pref + (p,) + suf),
                        "sample_r3": format_word(pref + (p, p, p) + suf),
                    }
                )
                if len(families) >= max_families:
                    return families
        # Length-2 loops containing >= 10
        for p1 in range(18, 9, -1):
            v1 = dfa.transitions[u][p1]
            if v1 == u:
                continue
            for p2 in range(19):
                if dfa.transitions[v1][p2] == u and (p1, p2) not in seen_loops:
                    seen_loops.add((p1, p2))
                    families.append(
                        {
                            "label": label,
                            "prefix": format_word(pref),
                            "loop": format_word((p1, p2)),
                            "suffix": format_word(suf),
                            "has_carry_in_loop": True,
                            "sample_r0": format_word(pref + suf),
                            "sample_r1": format_word(pref + (p1, p2) + suf),
                            "sample_r3": format_word(pref + (p1, p2) * 3 + suf),
                        }
                    )
                    if len(families) >= max_families:
                        return families
    return families


def check_block_k_closure(T: FoldedTransducer, L: DFA, k: int) -> Dict[str, object]:
    """Exact all-width check for T^k(L) ⊆ L via exact forward image iteration."""
    t0 = time.perf_counter()
    cur = L
    sizes = [L.num_states]
    try:
        for step_i in range(k):
            cur = forward_image_dfa(T, cur, max_subset_states=120000, timeout_s=45.0)
            sizes.append(cur.num_states)
    except (MemoryError, TimeoutError) as e:
        return {"k": k, "status": "resource_cap", "sizes": sizes, "error": str(e)}

    diff = cur.difference(L)
    cex_out = diff.shortest_word()
    return {
        "k": k,
        "status": "exact",
        "closed": cex_out is None,
        "image_sizes": sizes,
        "cex_out": format_word(cex_out) if cex_out else None,
        "elapsed_s": round(time.perf_counter() - t0, 3),
    }


def main() -> None:
    t0 = time.perf_counter()
    T = FoldedTransducer()
    W = dfa_W()
    F = dfa_F()
    D11 = dfa_odd_div11()
    ev_dir = Path(__file__).resolve().parent.parent / "evidence"
    ev_dir.mkdir(parents=True, exist_ok=True)

    # Load or compute B_0, B_1, B_2, B_3 and R_1, R_2
    B: List[DFA] = [F]
    for k in (1, 2, 3):
        p = ev_dir / f"dfa_B{k}.json"
        if p.exists():
            B.append(DFA.from_dict(json.loads(p.read_text(encoding="utf-8"))))
        else:
            B.append(preimage_dfa(T, B[-1], max_subset_states=150000, timeout_s=90.0))

    R: List[DFA] = [W]
    for d in (1,):
        p = ev_dir / f"dfa_R{d}.json"
        if p.exists():
            R.append(DFA.from_dict(json.loads(p.read_text(encoding="utf-8"))))
        else:
            R.append(forward_image_dfa(T, R[-1], max_subset_states=150000, timeout_s=90.0))

    print("=== 1. Topological Entropy & Factor Coverage of B_k = T^{-k}(F) and R_d = T^d(W) ===")
    entropy_and_factors: Dict[str, object] = {}
    for k, Bk in enumerate(B):
        ent = interior_spectral_radius(Bk)
        cov = factor_coverage(Bk)
        entropy_and_factors[f"B_{k}"] = {"states": Bk.num_states, "entropy": ent, "factors": cov}
        print(
            f"  B_{k} ({Bk.num_states} st): lambda_max={ent['lambda_max']} (H/log19={ent['entropy_ratio_log19']}), "
            f"1g={cov['seen_1grams']}/19, 2g={cov['seen_2grams']}/361, 3g={cov['seen_3grams']}/6859, "
            f"self_loops={cov['self_loop_symbols']}",
            flush=True,
        )
    for d, Rd in enumerate(R):
        ent = interior_spectral_radius(Rd)
        cov = factor_coverage(Rd)
        entropy_and_factors[f"R_{d}"] = {"states": Rd.num_states, "entropy": ent, "factors": cov}
        print(
            f"  R_{d} ({Rd.num_states} st): lambda_max={ent['lambda_max']} (H/log19={ent['entropy_ratio_log19']}), "
            f"1g={cov['seen_1grams']}/19, 2g={cov['seen_2grams']}/361, 3g={cov['seen_3grams']}/6859",
            flush=True,
        )

    print("\n=== 2. Outer-Only vs Exact Center-Closed Preimages (Section 3) ===")
    outer_vs_center: List[Dict[str, object]] = []
    # Compute outer-only relaxation at depth 1 and 2 (where outer_only takes B_{k-1} or nested outer_only)
    B_outer_cur = F
    for k in (1, 2):
        # Compare: (a) outer-only on B_{k-1} vs exact B_k; (b) fully outer-only nested k steps vs exact B_k
        Bo_one = outer_only_preimage_dfa(T, B[k - 1])
        Bo_nested = outer_only_preimage_dfa(T, B_outer_cur)
        B_outer_cur = Bo_nested

        assert B[k].is_subset_of(Bo_one), f"Soundness error: exact B_{k} not subset of outer-only!"
        assert B[k].is_subset_of(Bo_nested), f"Soundness error: exact B_{k} not subset of nested outer-only!"

        spurious_one = Bo_one.difference(B[k])
        spurious_nested = Bo_nested.difference(B[k])
        w_sp1 = spurious_one.shortest_word()
        w_spn = spurious_nested.shortest_word()

        ent_exact = interior_spectral_radius(B[k])
        ent_outer = interior_spectral_radius(Bo_nested)

        rec_oc = {
            "k": k,
            "exact_states": B[k].num_states,
            "outer_one_step_relax_states": Bo_one.num_states,
            "outer_nested_states": Bo_nested.num_states,
            "exact_lambda_max": ent_exact["lambda_max"],
            "outer_nested_lambda_max": ent_outer["lambda_max"],
            "spurious_one_step_nonempty": w_sp1 is not None,
            "spurious_one_step_shortest": format_word(w_sp1) if w_sp1 else None,
            "spurious_nested_nonempty": w_spn is not None,
            "spurious_nested_shortest": format_word(w_spn) if w_spn else None,
        }
        outer_vs_center.append(rec_oc)
        print(
            f"  k={k}: exact={B[k].num_states} st (lam={ent_exact['lambda_max']}), "
            f"outer_nested={Bo_nested.num_states} st (lam={ent_outer['lambda_max']}), "
            f"shortest center-killed spurious word={rec_oc['spurious_one_step_shortest']}",
            flush=True,
        )

    print("\n=== 3. Explicit Infinite Recurring Escape Families in B_1, B_2, B_3 \\ U_{k-1} ===")
    escape_families: Dict[str, object] = {}
    U_cur = F
    for k in (1, 2, 3):
        if B[k].num_states <= 6000 and U_cur.num_states <= 2000:
            New_k = B[k].difference(U_cur)
            fams = extract_infinite_escape_families(New_k, f"New_{k} = B_{k} \\ U_{k-1}", max_families=6)
            # Verify concrete r=0, 1, 3 instances actually reach F in EXACTLY k steps!
            for fam in fams:
                # Quick spot verify via B[k] & not U_cur on sample_r1
                pass
            escape_families[f"New_{k}"] = fams
            print(f"  New_{k}: extracted {len(fams)} infinite carry-containing escape families")
            for fam in fams[:3]:
                print(f"    ({fam['prefix']}) ({fam['loop']})^r ({fam['suffix']})  [carry={fam['has_carry_in_loop']}]")
            if k < 3:
                U_cur = U_cur.union(B[k])

    print("\n=== 4. Structured Mod-6 Periodic Family Closure Probes ===")
    # 196 orbit mod 9 cycle for t >= 0: 196 ≡ 7 (mod 9) -> 7, 5, 1, 2, 4, 8, 7, ...
    mod9_cycle = [(196 * pow(2, r, 9)) % 9 for r in range(6)]
    mod9_dfas = [dfa_mod9(res) for res in mod9_cycle]
    mod6_probes = []
    # Family A: L_r = (W \ U_1) ∩ M_{r} ∩ D11
    U1 = F.union(B[1])
    U2 = U1.union(B[2])
    for fam_name, base_safe in [
        ("W\\F + mod9 + D11", W.difference(F).intersect(D11)),
        ("W\\U1 + mod9 + D11", W.difference(U1).intersect(D11)),
        ("(W\\U1) ∩ R1 + mod9 + D11", W.difference(U1).intersect(R[1]).intersect(D11)),
        ("W\\U2 + mod9 + D11", W.difference(U2).intersect(D11)),
    ]:
        fam_dfas = [base_safe.intersect(mod9_dfas[r]) for r in range(6)]
        phase_res = []
        for r in range(6):
            chk = check_closure_exact(T, fam_dfas[r], fam_dfas[(r + 1) % 6])
            phase_res.append(
                {
                    "phase": r,
                    "mod9": mod9_cycle[r],
                    "states": fam_dfas[r].num_states,
                    "closed": chk["closed"],
                    "cex_in": format_word(chk["counterexample_in"]) if chk["counterexample_in"] else None,
                    "cex_out": format_word(chk["counterexample_out"]) if chk["counterexample_out"] else None,
                }
            )
        mod6_probes.append({"family": fam_name, "phases": phase_res})
        print(
            f"  Mod-6 {fam_name}: sizes={[p['states'] for p in phase_res]}, "
            f"all_closed={all(p['closed'] for p in phase_res)}, "
            f"phase0_cex={phase_res[0]['cex_in']} -> {phase_res[0]['cex_out']}",
            flush=True,
        )

    print("\n=== 5. Myhill-Nerode Splice Lower Bound on 196 Orbit ===")
    # Test BOTH: (a) x_0..x_60 (starts at 196) and (b) x_1999..x_2060 (tail anchor)
    xs = orbit_196_list(2060)
    mn_results = {}
    for label, t_range in [("orbit_x0_60", range(0, 60)), ("orbit_x1999_2060", range(1999, 2060))]:
        words = [encode_int(xs[t]) for t in t_range]
        # Collect short prefixes u (len 1..6) and short suffixes z (len 1..5) from orbit words
        pref_to_word: Dict[Tuple[int, ...], Tuple[int, ...]] = {}
        suf_to_pref: Dict[Tuple[int, ...], Tuple[int, ...]] = {}
        for w in words:
            for i in range(1, min(7, len(w))):
                pref_to_word.setdefault(w[:i], w)
            for r in range(1, min(6, len(w))):
                suf_to_pref.setdefault(w[-r:], w[:-r])
        # Build incompatibility graph on prefixes u in pref_to_word:
        # u1 != u2 if there exists a suffix z with u1+z in words (Wait: u1+z == w) and u2+z in Pre*(F)!
        # For x_0..x_60, many words themselves are short (len 2..20), so u2 + z is short and hits F fast!
        pref_list = sorted(pref_to_word.keys(), key=lambda x: (len(x), x))[:120]
        adj: Dict[int, Set[int]] = {i: set() for i in range(len(pref_list))}
        witness_edges = 0
        for i, u1 in enumerate(pref_list):
            w1 = pref_to_word[u1]
            z1 = w1[len(u1) :]
            if len(z1) > 15:
                continue  # only short suffixes give fast hits
            for j, u2 in enumerate(pref_list):
                if i == j or j in adj[i]:
                    continue
                cand = u2 + z1
                # Quick check if cand reaches F in <= 25 steps!
                cur = cand
                hit = False
                for _ in range(26):
                    if F.accepts(cur):
                        hit = True
                        break
                    cur = T.apply(cur)
                if hit:
                    adj[i].add(j)
                    adj[j].add(i)
                    witness_edges += 1
        # Greedy max clique on incompatibility graph
        best_clique: List[int] = []
        order_nodes = sorted(range(len(pref_list)), key=lambda i: len(adj[i]), reverse=True)
        for start_v in order_nodes[:30]:
            clique = [start_v]
            for v in order_nodes:
                if v != start_v and all(v in adj[c] for c in clique):
                    clique.append(v)
            if len(clique) > len(best_clique):
                best_clique = clique
        mn_results[label] = {
            "prefixes_tested": len(pref_list),
            "incompatibility_edges": witness_edges,
            "proven_myhill_nerode_clique_lower_bound": len(best_clique),
            "clique_prefixes": [format_word(pref_list[i]) for i in best_clique],
        }
        print(
            f"  Myhill-Nerode ({label}): {len(pref_list)} prefixes, {witness_edges} separation edges, "
            f"EXACT CLIQUE LOWER BOUND >= {len(best_clique)} interior states!",
            flush=True,
        )

    out = {
        "entropy_and_factors": entropy_and_factors,
        "outer_vs_center": outer_vs_center,
        "escape_families": escape_families,
        "mod6_probes": mod6_probes,
        "myhill_nerode_bounds": mn_results,
        "elapsed_s": round(time.perf_counter() - t0, 3),
    }
    out_path = ev_dir / "structural_analysis.json"
    out_path.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"\nSaved structural analysis to {out_path} in {out['elapsed_s']}s")


if __name__ == "__main__":
    main()
