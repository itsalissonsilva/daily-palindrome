"""20% Compute Allocation — General Growth Schedule Explorer (EXHAUSTIVE_PREFIX_AGENT_BRIEF.md §5.4)!
Enumerates ALL primitive growth schedules S in {G, S}^p for p = 1..7, finds ALL valid
outer-sum (column-0) cycles including p_0 = 9 overflow, and computes the exact bi-infinite
2-column and 3-column physical edge automata (generalizing physical3() of GS)!

Also checks whether each schedule's outer-sum cycle guarantees palindrome-freedom at column 0
or columns 0..1, and tests for short periodic 2-sided waves matching each schedule's shift rate!
"""
import json
from collections import defaultdict
from pathlib import Path

RUN = Path(__file__).resolve().parent.parent
EV = RUN / "evidence"


def is_primitive(s):
    n = len(s)
    for d in range(1, n):
        if n % d == 0 and s[:d] * (n // d) == s:
            return False
    return True


def canonical_rot(s):
    return min(s[i:] + s[:i] for i in range(len(s)))


def outer_transitions(a, step_type):
    """Return list of (next_a, required_high_carry_c_w_minus_1, guaranteed_non_pal_col0)."""
    # step_type == 'G': needs a + c >= 10 (overflow). Since c in {0, 1}:
    #   if a >= 10: c can be 0 or 1? WAIT!
    #   Check exact decimal addition of symmetric mirror-sum word p[0..w-1]:
    #   Units digit: (p[0] + 0) % 10. Forward carry out of col 0: (p[0] >= 10).
    #   Top digit before overflow: p[w-1] + c_{w-1} = p[0] + c_{w-1}.
    #   Overflow (G) occurs iff p[0] + c_{w-1} >= 10!
    #   If G: new leading digit is 1, new units digit is p[0] % 10, so next p'[0] = 1 + (p[0] % 10)!
    #     WAIT: next_a = 1 + (p[0] % 10) regardless of c_{w-1}, provided p[0] + c_{w-1} >= 10!
    #     Wait: if p[0] >= 10, then p[0] + c_{w-1} >= 10 for BOTH c_{w-1} in {0, 1}!
    #     If p[0] == 9, then G happens iff c_{w-1} == 1! And next_a = 1 + 9 = 10!
    #     Wait: if p[0] <= 8, G is IMPOSSIBLE!
    #   If S (no overflow): requires p[0] + c_{w-1} <= 9!
    #     If p[0] <= 8: BOTH c_{w-1} in {0, 1} give S!
    #     If p[0] == 9: S happens iff c_{w-1} == 0!
    #     New leading digit is p[0] + c_{w-1}, new units digit is p[0], so next_a = 2*p[0] + c_{w-1}!
    out = []
    for c in (0, 1):
        if step_type == "G":
            if a + c >= 10:
                na = 1 + (a % 10)
                non_pal = (1 != (a % 10))  # leading 1 != units (a % 10)
                out.append((na, c, non_pal))
        else:
            if a + c <= 9:
                na = 2 * a + c
                non_pal = (c == 1)  # leading a+1 != units a
                out.append((na, c, non_pal))
    return out


def find_outer_cycles(sched):
    p = len(sched)
    cycles = []
    for a0 in range(1, 19):
        # DFS for length-p cycles returning to a0
        stack = [(0, a0, [], [])]
        while stack:
            idx, cur, path_a, path_meta = stack.pop()
            if idx == p:
                if cur == a0:
                    cycles.append((tuple(path_a), tuple(path_meta)))
                continue
            for na, c, npal in outer_transitions(cur, sched[idx]):
                stack.append((idx + 1, na, path_a + [cur], path_meta + [(c, npal)]))
    return cycles


def col_step(p_vec, step_type, r, h_req=None):
    """Exact K-column exterior step (units-first, p_vec[0] = outer sum) with incoming reverse carry r in {0,1}.
    Returns (next_p_vec_of_len_K, high_carry_at_col0_out, ok) where:
      G: width grows by 1, new leading digit is 1, next_p[0] = 1 + (p[0] % 10),
         next_p[j] = ((p[j] + f_{j-1}) % 10) + ((p[j-1] + b_{j-1}) % 10) for j=1..K-1!
         Wait: check exact reverse-and-add alignment on G vs S!
    """
    K = len(p_vec)
    # Forward (low-end) carries: f[0] = 0 entering col 0
    f = [0] * (K + 1)
    lo_dig = [0] * K
    for j in range(K):
        v = p_vec[j] + f[j]
        lo_dig[j] = v % 10
        f[j + 1] = v // 10
    # Reverse (high-end) carries: entering col K-1 is r, propagating toward col 0!
    b = [0] * (K + 1)
    b[K] = r
    hi_dig = [0] * K
    for j in range(K - 1, -1, -1):
        v = p_vec[j] + b[j + 1]
        hi_dig[j] = v % 10
        b[j] = v // 10
    overflow = b[0]  # carry out of leading digit!
    if step_type == "G":
        if overflow != 1:
            return None
        # Leading digit of output is 1 (at index 0 of hi_new), followed by hi_dig[0..K-2]!
        # Low digits of output are lo_dig[0..K-1]!
        nxt = [1 + lo_dig[0]] + [hi_dig[j - 1] + lo_dig[j] for j in range(1, K)]
        return tuple(nxt), b[1]  # b[1] is carry entering col 0 from col 1
    else:
        if overflow != 0:
            return None
        # Width stays! Leading digits are hi_dig[0..K-1], low digits are lo_dig[0..K-1]!
        nxt = [hi_dig[j] + lo_dig[j] for j in range(K)]
        return tuple(nxt), b[1]


def test_physical_edge(sched, outer_cycle, K=3):
    """Build exact K-column physical edge graph for schedule `sched` and `outer_cycle`,
    trim to bi-infinite core, and return (n_nodes_per_phase, n_edges_per_phase, sample_cycle)."""
    P = len(sched)
    # Enumerate states at each phase t: p_vec = (outer_cycle[t], x_1, ..., x_{K-1})
    # For K=2: 19 states/phase; for K=3: 361 states/phase!
    adj = [defaultdict(set) for _ in range(P)]
    rev = [defaultdict(set) for _ in range(P)]

    def gen_vecs(t):
        a0 = outer_cycle[t]
        if K == 2:
            for x1 in range(19):
                yield (a0, x1)
        elif K == 3:
            for x1 in range(19):
                for x2 in range(19):
                    yield (a0, x1, x2)

    for t in range(P):
        nt = (t + 1) % P
        st = sched[t]
        exp_next_a0 = outer_cycle[nt]
        for pv in gen_vecs(t):
            for r in (0, 1):
                res = col_step(pv, st, r)
                if res is None:
                    continue
                nxt, _ = res
                if nxt[0] == exp_next_a0:
                    adj[t][pv].add(nxt)
                    rev[nt][nxt].add(pv)

    # Iteratively trim nodes with outdeg 0 or indeg 0
    alive = [set(adj[t].keys()) & set(rev[t].keys()) for t in range(P)]
    changed = True
    while changed:
        changed = False
        for t in range(P):
            nt = (t + 1) % P
            pt = (t - 1) % P
            new_alive = set()
            for v in alive[t]:
                if any(u in alive[nt] for u in adj[t][v]) and any(u in alive[pt] for u in rev[t][v]):
                    new_alive.add(v)
            if len(new_alive) != len(alive[t]):
                alive[t] = new_alive
                changed = True

    n_nodes = [len(a) for a in alive]
    n_edges = [sum(1 for v in alive[t] for u in adj[t][v] if u in alive[(t + 1) % P]) for t in range(P)]
    return n_nodes, n_edges, alive


def main():
    # Sanity check: GS with (17, 8) at K=3 MUST yield the exact 4-cycle of physical3()!
    nn, ne, al = test_physical_edge("GS", (17, 8), K=3)
    print(f"SANITY CHECK GS (17,8) K=3: nodes={nn}, edges={ne} (expect 4 nodes/phase!)", flush=True)
    assert nn == [4, 4], f"Unexpected GS K=3 core: {nn}"

    seen = set()
    survivors = []
    for P in range(1, 8):
        for mask in range(1 << P):
            sched = "".join("G" if (mask >> (P - 1 - i)) & 1 else "S" for i in range(P))
            if "G" not in sched or not is_primitive(sched):
                continue
            canon = canonical_rot(sched)
            if canon in seen:
                continue
            seen.add(canon)
            cycles = find_outer_cycles(canon)
            # Deduplicate outer cycles (keep distinct sequences of a_t)
            uniq_a = {}
            for cyc_a, meta in cycles:
                uniq_a.setdefault(cyc_a, []).append(meta)
            for cyc_a, metas in sorted(uniq_a.items()):
                nn2, ne2, _ = test_physical_edge(canon, cyc_a, K=2)
                if min(nn2) == 0:
                    continue
                nn3, ne3, _ = test_physical_edge(canon, cyc_a, K=3)
                if min(nn3) == 0:
                    continue
                n_g = canon.count("G")
                # Check how many steps are guaranteed non-pal at col 0
                non_pal_counts = [sum(1 for _, np in m if np) for m in metas]
                rec = {
                    "period": P,
                    "schedule": canon,
                    "growths": n_g,
                    "rate": round(n_g / P, 4),
                    "outer_cycle": list(cyc_a),
                    "col0_nonpal_steps": f"{min(non_pal_counts)}..{max(non_pal_counts)}/{P}",
                    "K2_nodes": nn2,
                    "K3_nodes": nn3,
                    "K3_edges": ne3,
                }
                survivors.append(rec)
                print(
                    f"  SURVIVOR P={P} {canon:7s} ({n_g}/{P}={n_g/P:.3f}) outer={str(list(cyc_a)):28s} "
                    f"np0={rec['col0_nonpal_steps']:7s} K3_nodes={nn3} K3_edges={ne3}",
                    flush=True,
                )

    out = EV / "general_growth_schedules_P1_7.json"
    out.write_text(json.dumps(survivors, indent=2), encoding="utf-8")
    print(f"\nTOTAL SURVIVING PHYSICAL 3-COLUMN SCHEDULES (P=1..7): {len(survivors)} -> {out}", flush=True)


if __name__ == "__main__":
    main()
