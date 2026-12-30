"""Exhaustive Periodic-Bulk Lychrel Template Classifier & Multi-Base Mechanism Inspector.

1. Inspect known proven Lychrel seeds in Base 2 (10110), Base 4, Base 11 (177), Base 17
   to see their exact `digits` and `row` bulk periodicities!
2. Construct the EXACT finite transition graph on period-p row-bulks P in {0..2b-2}^p
   for Base 10 (p = 1, 2, 3) under Stay (S) and Growth (G):
     - Low carry propagates forward:  c_lo[(i+1)%p] = (P[i] + c_lo[i]) // b
     - High carry propagates backward: c_hi[(i-1)%p] = (P[i] + c_hi[i]) // b
     - Under S: P'[i] = (P[i] + c_lo[i])%b + (P[i] + c_hi[i])%b
     - Under G: P'[i] = (P[i] + c_lo[i])%b + (P[(i-1)%p] + c_hi[(i-1)%p])%b
   Note: When P != (b-1)^p, BOTH c_lo and c_hi are UNIQUE; when P = (b-1)^p, each can be 0 or 1.
3. Classify ALL strongly connected components (SCCs) / cycles containing at least one G-edge
   in Base 10 for p = 1, 2, 3 (and compare with Base 2, 4, 11, 17)!
"""

from __future__ import annotations

import json
from pathlib import Path
from typing import Dict, List, Set, Tuple


def to_base(n: int, b: int) -> List[int]:
    """MSB-first digits in base b."""
    if n == 0:
        return [0]
    out = []
    while n > 0:
        out.append(n % b)
        n //= b
    return out[::-1]


def from_base(digs: List[int], b: int) -> int:
    val = 0
    for d in digs:
        val = val * b + d
    return val


def rev_add_base(n: int, b: int) -> int:
    d = to_base(n, b)
    return n + from_base(d[::-1], b)


def inspect_proven_lychrel_bases() -> dict:
    print("=== 1. Inspecting Proven Non-Converging Seeds Across Bases ===", flush=True)
    # Base 2: 10110_2 = 22
    # Base 4: let's find smallest non-converging seed in 200 steps!
    # Base 11: 177_11 = 1*121 + 7*11 + 7 = 205
    # Base 17: find smallest non-converging seed in 200 steps!
    examples = {}
    for b, known in [(2, [22]), (4, None), (11, [205]), (17, None)]:
        seeds = known
        if seeds is None:
            seeds = []
            for n in range(1, b**4):
                x = n
                hit = False
                for _ in range(120):
                    x = rev_add_base(x, b)
                    d = to_base(x, b)
                    if d == d[::-1]:
                        hit = True
                        break
                if not hit:
                    seeds.append(n)
                    if len(seeds) >= 2:
                        break
        print(f"\n  --- Base {b}: seeds={seeds} (base-{b}: {[to_base(s, b) for s in seeds]}) ---", flush=True)
        b_info = []
        for s in seeds[:1]:
            x = s
            hist = []
            for t in range(18):
                d = to_base(x, b)
                W = len(d)
                row = [d[i] + d[W - 1 - i] for i in range(W)]
                half = row[: (W + 1) // 2]
                nxt = rev_add_base(x, b)
                grew = len(to_base(nxt, b)) - W
                hist.append({"t": t, "W": W, "grew": grew, "digits": d, "half_row": half})
                if t >= 8:
                    print(f"    t={t:2d} W={W:2d} {'G' if grew else 'S'} | digs={''.join(f'{v:x}' if b<=16 else f'{v:02d}.' for v in d)} | half_row={half}", flush=True)
                x = nxt
            b_info.append({"seed": s, "seed_digits": to_base(s, b), "hist_tail": hist[-6:]})
        examples[str(b)] = b_info
    return examples


def periodic_carries_forward(P: Tuple[int, ...], b: int) -> List[Tuple[int, ...]]:
    """All periodic carry vectors c_lo satisfying c[(i+1)%p] = (P[i] + c[i]) // b."""
    p = len(P)
    sols = []
    for c0 in (0, 1):
        c = [0] * p
        c[0] = c0
        for i in range(p - 1):
            c[i + 1] = (P[i] + c[i]) // b
        if (P[p - 1] + c[p - 1]) // b == c0:
            sols.append(tuple(c))
    return sols


def periodic_carries_backward(P: Tuple[int, ...], b: int) -> List[Tuple[int, ...]]:
    """All periodic carry vectors c_hi satisfying c[(i-1)%p] = (P[i] + c[i]) // b."""
    p = len(P)
    sols = []
    for c_last in (0, 1):
        c = [0] * p
        c[p - 1] = c_last
        for i in range(p - 1, 0, -1):
            c[i - 1] = (P[i] + c[i]) // b
        if (P[0] + c[0]) // b == c_last:
            sols.append(tuple(c))
    return sols


def step_bulk(P: Tuple[int, ...], b: int, step: str) -> List[Tuple[Tuple[int, ...], Tuple[int, ...], Tuple[int, ...]]]:
    """Returns list of (P_next, c_lo, c_hi) for step in ('S', 'G')."""
    p = len(P)
    clos = periodic_carries_forward(P, b)
    chis = periodic_carries_backward(P, b)
    out = []
    for cl in clos:
        lo_d = [(P[i] + cl[i]) % b for i in range(p)]
        for ch in chis:
            hi_d = [(P[i] + ch[i]) % b for i in range(p)]
            if step == "S":
                Pn = tuple(lo_d[i] + hi_d[i] for i in range(p))
            else:
                Pn = tuple(lo_d[i] + hi_d[(i - 1) % p] for i in range(p))
            out.append((Pn, cl, ch))
    return out


def canonical_rot(P: Tuple[int, ...]) -> Tuple[int, ...]:
    p = len(P)
    return min(P[i:] + P[:i] for i in range(p))


def analyze_periodic_bulks(b: int, p: int) -> dict:
    """Build exact directed graph on period-p bulks (up to cyclic rotation!) in base b,
    and find ALL strongly connected components (SCCs) / cycles containing at least one G edge!"""
    max_s = 2 * b - 2
    # Generate canonical rotations
    from itertools import product

    nodes: List[Tuple[int, ...]] = []
    seen: Set[Tuple[int, ...]] = set()
    for P in product(range(max_s + 1), repeat=p):
        c = canonical_rot(P)
        if c not in seen:
            seen.add(c)
            nodes.append(c)
    node_id = {c: i for i, c in enumerate(nodes)}
    N = len(nodes)

    adj: List[List[Tuple[int, str, Tuple[int, ...], Tuple[int, ...]]]] = [[] for _ in range(N)]
    for u, P in enumerate(nodes):
        for step in ("S", "G"):
            for Pn, cl, ch in step_bulk(P, b, step):
                v = node_id[canonical_rot(Pn)]
                adj[u].append((v, step, cl, ch))

    # Iterative Tarjan SCC on all edges
    index_counter = 0
    stack: List[int] = []
    on_stack = [False] * N
    index = [-1] * N
    lowlink = [0] * N
    sccs: List[List[int]] = []

    for start in range(N):
        if index[start] != -1:
            continue
        call_stack = [(start, 0)]
        index[start] = lowlink[start] = index_counter
        index_counter += 1
        stack.append(start)
        on_stack[start] = True
        while call_stack:
            v, ei = call_stack[-1]
            if ei < len(adj[v]):
                call_stack[-1] = (v, ei + 1)
                w = adj[v][ei][0]
                if index[w] == -1:
                    index[w] = lowlink[w] = index_counter
                    index_counter += 1
                    stack.append(w)
                    on_stack[w] = True
                    call_stack.append((w, 0))
                elif on_stack[w]:
                    if index[w] < lowlink[v]:
                        lowlink[v] = index[w]
            else:
                call_stack.pop()
                if call_stack:
                    parent = call_stack[-1][0]
                    if lowlink[v] < lowlink[parent]:
                        lowlink[parent] = lowlink[v]
                if lowlink[v] == index[v]:
                    comp = []
                    while True:
                        w = stack.pop()
                        on_stack[w] = False
                        comp.append(w)
                        if w == v:
                            break
                    sccs.append(comp)

    # Filter non-trivial SCCs (either >1 node or has a self-loop) that contain at least one G-edge!
    g_sccs = []
    all_nontriv = []
    for comp in sccs:
        cset = set(comp)
        edges_in = []
        for u in comp:
            for v, step, cl, ch in adj[u]:
                if v in cset:
                    edges_in.append((u, v, step, cl, ch))
        if not edges_in:
            continue
        has_g = any(e[2] == "G" for e in edges_in)
        all_carry_free = all(all(val < b for val in nodes[u]) for u in comp)
        no_carry_free = all(any(val >= b for val in nodes[u]) for u in comp)
        info = {
            "size": len(comp),
            "has_G": has_g,
            "all_F": all_carry_free,
            "avoids_F_in_bulk": no_carry_free,
            "nodes": [list(nodes[u]) for u in comp[:20]],
            "edges_sample": [
                {"from": list(nodes[u]), "to": list(nodes[v]), "step": step, "cl": list(cl), "ch": list(ch)}
                for (u, v, step, cl, ch) in edges_in[:20]
            ],
        }
        all_nontriv.append(info)
        if has_g:
            g_sccs.append(info)

    print(
        f"  Base {b:2d}, period p={p}: {N:5d} canonical bulks | {len(all_nontriv):2d} non-trivial SCCs | "
        f"{len(g_sccs):2d} SCCs with >=1 G-edge:",
        flush=True,
    )
    for sc in g_sccs:
        print(
            f"    SCC size={sc['size']:3d} avoids_F={str(sc['avoids_F_in_bulk']):5s} all_F={str(sc['all_F']):5s} "
            f"nodes={sc['nodes'][:10]}",
            flush=True,
        )
    return {"base": b, "period": p, "num_bulks": N, "g_sccs": g_sccs, "nontriv_count": len(all_nontriv)}


def main() -> None:
    ex = inspect_proven_lychrel_bases()
    print("\n=== 2. Exhaustive Periodic-Bulk SCC Classification ===", flush=True)
    bulk_results = []
    for b, max_p in [(2, 4), (4, 3), (11, 3), (17, 2), (10, 3)]:
        for p in range(1, max_p + 1):
            bulk_results.append(analyze_periodic_bulks(b, p))

    ev_dir = Path(__file__).resolve().parent.parent / "evidence"
    (ev_dir / "periodic_bulk_lychrel_classifier.json").write_text(
        json.dumps({"examples": ex, "bulk_sccs": bulk_results}, indent=2), encoding="utf-8"
    )
    print("\nSaved evidence/periodic_bulk_lychrel_classifier.json.", flush=True)


if __name__ == "__main__":
    main()
