"""Compute exact maximum and minimum asymptotic width-growth rates alpha_max(L), alpha_min(L)
for outer prefix lengths L = 1, 2, 3 (and 4 on restricted cycles) using the exact relaxed
outer-column transition graph!

At L = 1 (Continuum.EnergyAge):
  alpha_min(1) = 1/4 = 0.2500 (cycle: 1 -> 2 -> 5 -> 10 -> 1, schedule GSSS)
  alpha_max(1) = 1/2 = 0.5000 (cycle: 8 -> 17 -> 8, schedule GS)

Question: Do alpha_max(L) < 1/2 or alpha_min(L) > 1/4 tighten at L = 2 or L = 3?
If YES, that yields an IMMEDIATE unconditional tightening of `2W+348 <= t <= 4W-1412`!
If NO, we obtain explicit L-column cycles (and test if real positive integers achieve them!).
"""

from __future__ import annotations

from collections import deque
import json
from pathlib import Path
import time
from typing import Dict, List, Set, Tuple

from odd_q_explorer import EDGE_TBL, FRAME_G, FRAME_S


def build_forward_outer_graph(L: int) -> Tuple[List[Tuple[int, ...]], List[List[Tuple[int, int]]]]:
    """Build exact forward outer-L transition graph:
    Nodes: u = (u_0, ..., u_{L-1}) with u_0 in 1..18, u_i in 0..18.
    Edge u -> v with weight g in {0, 1} iff u is in relaxed_outer_parents(v, 'G' if g else 'S'),
    i.e. there exists a valid local outer carry run mapping u to v with width growth g!
    """
    # Actually forward generation is MUCH faster and cleaner!
    # For a given input u = (u_0..u_{L-1}) and mode g in {0, 1}:
    #   start frame = (0, 1, 1) if g else (0, 0, 10)
    #   Wait: forward from u with unknown high-carry e at each column:
    #   At col i with frame (a, b, h) and input u_i:
    #     f, l = divmod(u_i + a, 10)
    #     choose e in {0, 1} such that (u_i + e) // 10 == b
    #     z = (u_i + e) % 10
    #     q_i = (l + h) if g else (l + z)
    #     next frame = (f, e, z) if g else (f, e, 10)
    #   Check: this is IDENTICAL to EDGE_TBL!
    # Build node list
    nodes: List[Tuple[int, ...]] = []
    if L == 1:
        nodes = [(u0,) for u0 in range(1, 19)]
    elif L == 2:
        nodes = [(u0, u1) for u0 in range(1, 19) for u1 in range(19)]
    elif L == 3:
        nodes = [(u0, u1, u2) for u0 in range(1, 19) for u1 in range(19) for u2 in range(19)]
    else:
        raise ValueError("L <= 3 for full graph")

    idx_of = {u: i for i, u in enumerate(nodes)}
    adj: List[List[Tuple[int, int]]] = [[] for _ in range(len(nodes))]

    for i, u in enumerate(nodes):
        edges_seen: Set[Tuple[int, int]] = set()
        for g in (0, 1):
            start_f = FRAME_G if g else FRAME_S
            states = [(start_f, ())]
            for u_col in u:
                nxt = []
                for (a, b, h), q_pref in states:
                    f, l = divmod(u_col + a, 10)
                    for e in (0, 1):
                        b2, z = divmod(u_col + e, 10)
                        if b2 != b:
                            continue
                        q = (l + h) if g else (l + z)
                        if 0 <= q <= 18:
                            nf = (f, e, z) if g else (f, e, 10)
                            nxt.append((nf, q_pref + (q,)))
                states = nxt
                if not states:
                    break
            for _, q_word in states:
                if q_word[0] == 0:
                    continue
                j = idx_of[q_word]
                if (j, g) not in edges_seen:
                    edges_seen.add((j, g))
                    adj[i].append((j, g))
    return nodes, adj


def check_cycle_rate(
    nodes: List[Tuple[int, ...]],
    adj: List[List[Tuple[int, int]]],
    mode: str,
) -> Dict[str, object]:
    """Use Howard's policy iteration / Bellman-Ford / binary search for exact max or min mean cycle!
    Since weights are in {0, 1}, binary search + Bellman-Ford (or Howard's algorithm) finds exact rational p/q!
    """
    n = len(nodes)
    # First restrict to largest SCCs? No, binary search over rational lambda in [0, 1] using Bellman-Ford!
    # Wait: even cleaner & EXACT — Howard's policy iteration on max/min mean cycle!
    # First prune nodes with out-degree 0 iteratively!
    outdeg = [len(adj[i]) for i in range(n)]
    alive = [outdeg[i] > 0 for i in range(n)]
    # Make sure every alive node has at least one edge to an alive node
    changed = True
    while changed:
        changed = False
        for i in range(n):
            if alive[i] and not any(alive[j] for j, _ in adj[i]):
                alive[i] = False
                changed = True

    alive_ids = [i for i in range(n) if alive[i]]
    remap = {old: new for new, old in enumerate(alive_ids)}
    m = len(alive_ids)
    radj: List[List[Tuple[int, int]]] = [
        [(remap[j], g) for j, g in adj[old] if alive[j]] for old in alive_ids
    ]

    sign = 1.0 if mode == "max" else -1.0

    # Binary search on target mean mu in [0.0, 1.0] (precision 1e-7) to detect positive cycle in (sign * (g - mu))
    # Wait: check exact threshold mu = 0.5000001 / 0.4999999 and 0.2500001 / 0.2499999 first!
    def has_positive_cycle(mu: float) -> Tuple[bool, List[Tuple[int, int]]]:
        # Bellman-Ford looking for cycle with sum (sign * (g - mu)) > 1e-11
        dist = [0.0] * m
        parent = [-1] * m
        parent_g = [0] * m
        last_upd = -1
        # Relax up to m iterations (early stop if no update!)
        for it in range(m):
            last_upd = -1
            for u in range(m):
                du = dist[u]
                for v, g in radj[u]:
                    w = sign * (g - mu)
                    if du + w > dist[v] + 1e-12:
                        dist[v] = du + w
                        parent[v] = u
                        parent_g[v] = g
                        last_upd = v
            if last_upd == -1:
                return False, []
        # Trace back m steps to enter the cycle
        cur = last_upd
        for _ in range(m):
            cur = parent[cur]
        # Extract cycle
        cyc = []
        start = cur
        while True:
            p = parent[cur]
            cyc.append((p, parent_g[cur]))
            cur = p
            if cur == start:
                break
        cyc.reverse()
        return True, cyc

    lo, hi = 0.0, 1.0
    best_cyc: List[Tuple[int, int]] = []
    if mode == "max":
        for _ in range(30):
            mid = 0.5 * (lo + hi)
            ok, cyc = has_positive_cycle(mid)
            if ok:
                lo = mid
                best_cyc = cyc
            else:
                hi = mid
        rate = lo
    else:
        for _ in range(30):
            mid = 0.5 * (lo + hi)
            ok, cyc = has_positive_cycle(mid)
            if ok:
                hi = mid
                best_cyc = cyc
            else:
                lo = mid
        rate = hi

    # Compute exact rational mean of best_cyc!
    if best_cyc:
        num = sum(g for _, g in best_cyc)
        den = len(best_cyc)
        exact_rate = f"{num}/{den} = {num/den:.6f}"
        cyc_words = [list(nodes[alive_ids[u]]) for u, _ in best_cyc]
        cyc_sched = "".join("G" if g else "S" for _, g in best_cyc)
    else:
        exact_rate = f"{rate:.6f}"
        cyc_words = []
        cyc_sched = ""

    return {
        "mode": mode,
        "alive_nodes": m,
        "approx_rate": round(rate, 6),
        "exact_cycle_rate": exact_rate,
        "cycle_len": len(best_cyc),
        "cycle_sched_oldest_first": cyc_sched,
        "cycle_words": cyc_words[:12],
    }


def main() -> None:
    results = {}
    for L in (1, 2):
        t0 = time.perf_counter()
        nodes, adj = build_forward_outer_graph(L)
        r_max = check_cycle_rate(nodes, adj, "max")
        r_min = check_cycle_rate(nodes, adj, "min")
        print(f"=== Outer L = {L} ({len(nodes)} nodes, {time.perf_counter()-t0:.2f}s) ===", flush=True)
        print(f"  MAX growth rate: {r_max['exact_cycle_rate']} | sched={r_max['cycle_sched_oldest_first']} | words={r_max['cycle_words']}", flush=True)
        print(f"  MIN growth rate: {r_min['exact_cycle_rate']} | sched={r_min['cycle_sched_oldest_first']} | words={r_min['cycle_words']}", flush=True)
        results[f"L={L}"] = {"max": r_max, "min": r_min}

    # Check if there exists a real integer witness achieving (GS)^10 and (GSSS)^10!
    print("\n=== Checking real integers achieving (GS)^k and (GSSS)^k ===", flush=True)
    # Test if L=2 max cycle (GS) and min cycle (GSSS) extend to real positive integers of width 30!
    for label, seed_digits in [
        ("pure_8_17_test_1", "4" * 30),
        ("pure_8_17_test_2", "89" * 15),
        ("pure_8_17_test_3", "8" + "9" * 28 + "9"),
        ("pure_gsss_test_1", "1" + "0" * 28 + "0"),
    ]:
        n = int(seed_digits)
        gs = ""
        for _ in range(25):
            nxt = n + int(str(n)[::-1])
            gs += "G" if len(str(nxt)) > len(str(n)) else "S"
            n = nxt
        print(f"  {label:18s}: alpha={gs.count('G')/len(gs):.3f} sched={gs}", flush=True)

    ev_dir = Path(__file__).resolve().parent.parent / "evidence"
    (ev_dir / "outer_growth_bounds.json").write_text(json.dumps(results, indent=2), encoding="utf-8")


if __name__ == "__main__":
    main()
