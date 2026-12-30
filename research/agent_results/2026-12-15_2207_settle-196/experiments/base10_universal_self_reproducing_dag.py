"""BULK-INDEPENDENT Self-Reproducing Outer-Half-Row Obstruction in Base 10 (L = 2..9)!

Checks whether the forward outer-cycle transducer graph R(sched) from `init_st` contains
ANY directed cycle at all (which is NECESSARY and SUFFICIENT for the existence of ANY
right-infinite self-reproducing outer half-row r_0, r_1, r_2, ... under schedule `sched`,
REGARDLESS of bulk — periodic of ANY period p >= 1, multi-bulk, quasiperiodic, or aperiodic!).

If R(sched) is a finite DAG of max depth D_max, then NO positive integer n can even preserve
its first (D_max + 1) outer columns under T^L with growth schedule `sched` — completely
ruling out ALL possible self-reproducing templates (not just 9^k or period-3 bulks)!
"""

from __future__ import annotations

from collections import deque
import json
from pathlib import Path
import time
from typing import Dict, List, Set, Tuple

from base10_transducer_exhaustive_L10 import valid_cyclic_scheds


def analyze_bulk_independent_graph(b: int, sched: str, max_states: int = 300000) -> dict:
    T = len(sched)
    gs = [1 if ch == "G" else 0 for ch in sched]
    max_a = 2 * b - 2
    init_st = tuple((0, gs[t], 1 if gs[t] == 1 else -1) for t in range(T))

    def transitions(st, is_col0: bool) -> Set[tuple]:
        out: Set[tuple] = set()
        a0_start = 1 if is_col0 else 0
        for a0 in range(a0_start, max_a + 1):
            stack = [(0, a0, ())]
            while stack:
                t, at, nst_acc = stack.pop()
                if is_col0 and at == 0:
                    continue
                c_lo, c_hi_need, prev_hi = st[t]
                lo_s = at + c_lo
                lo_d = lo_s % b
                c_lo_nxt = lo_s // b
                g = gs[t]
                for c_hi_in in (0, 1):
                    hi_s = at + c_hi_in
                    if hi_s // b != c_hi_need:
                        continue
                    hi_d = hi_s % b
                    anxt = (lo_d + prev_hi) if g == 1 else (lo_d + hi_d)
                    if anxt > max_a:
                        continue
                    nt = (c_lo_nxt, c_hi_in, hi_d if g == 1 else -1)
                    if t + 1 == T:
                        if anxt == a0:
                            out.add(nst_acc + (nt,))
                    else:
                        stack.append((t + 1, anxt, nst_acc + (nt,)))
        return out

    # Build full reachable graph from col 0 (col 0 has a_t >= 1, subsequent cols have a_t >= 0)
    ids: Dict[tuple, int] = {}
    states: List[tuple] = []
    adj: List[List[int]] = []
    q = deque()

    col0_dsts = transitions(init_st, True)
    for dst in col0_dsts:
        if dst not in ids:
            ids[dst] = len(states)
            states.append(dst)
            adj.append([])
            q.append(ids[dst])

    capped = False
    while q:
        if len(states) >= max_states:
            capped = True
            break
        u = q.popleft()
        dsts = transitions(states[u], False)
        for dst in dsts:
            vid = ids.get(dst)
            if vid is None:
                vid = len(states)
                ids[dst] = vid
                states.append(dst)
                adj.append([])
                q.append(vid)
            adj[u].append(vid)

    N = len(states)
    if capped:
        return {"base": b, "sched": sched, "N": N, "capped": True, "has_cycle": None, "max_depth": None}
    if N == 0:
        return {"base": b, "sched": sched, "N": 0, "capped": False, "has_cycle": False, "max_depth": 0}

    # Kahn's topological sort: detects cycles AND computes exact longest path (max_depth) if DAG!
    indeg = [0] * N
    for u in range(N):
        for v in adj[u]:
            indeg[v] += 1
    # Wait: compute max depth starting from col0_dsts (depth 1)!
    # First check cycle via Kahn on ALL nodes
    kq = deque([u for u in range(N) if indeg[u] == 0])
    topo = []
    while kq:
        u = kq.popleft()
        topo.append(u)
        for v in adj[u]:
            indeg[v] -= 1
            if indeg[v] == 0:
                kq.append(v)

    has_cycle = (len(topo) < N)
    max_depth = None
    if not has_cycle:
        dist = [-1] * N
        for dst in col0_dsts:
            dist[ids[dst]] = 1
        for u in topo:
            if dist[u] < 0:
                continue
            for v in adj[u]:
                if dist[u] + 1 > dist[v]:
                    dist[v] = dist[u] + 1
        max_depth = max(dist)

    return {
        "base": b,
        "sched": sched,
        "N": N,
        "capped": False,
        "has_cycle": has_cycle,
        "max_depth": max_depth,
        "cycle_nodes": N - len(topo),
    }


def main() -> None:
    print("=== BULK-INDEPENDENT Self-Reproducing Outer Half-Row Check: BASE 10 (L = 2..9) ===", flush=True)
    res_b10 = []
    for L in range(2, 10):
        scheds = valid_cyclic_scheds(L)
        t0 = time.perf_counter()
        cyc_list = []
        max_d = 0
        for sc in scheds:
            r = analyze_bulk_independent_graph(10, sc, max_states=300000)
            res_b10.append(r)
            if r["has_cycle"]:
                cyc_list.append((sc, r["N"], r["cycle_nodes"]))
            elif r["max_depth"] is not None:
                max_d = max(max_d, r["max_depth"])
        print(
            f"  L={L} ({len(scheds):2d} scheds): ACYCLIC_DAG={len(scheds)-len(cyc_list):2d}/{len(scheds):2d} | "
            f"HAS_CYCLE={len(cyc_list):2d} {cyc_list} | max_DAG_depth={max_d} ({time.perf_counter()-t0:.2f}s)",
            flush=True,
        )

    print("\n=== Comparison with Bases 2, 4, 6, 8, 11 ===", flush=True)
    comp = []
    for b, sc in [(2, "SG"), (4, "SSG"), (6, "SG"), (8, "SG"), (8, "SSSG"), (11, "SSG")]:
        r = analyze_bulk_independent_graph(b, sc, max_states=50000)
        comp.append(r)
        print(f"  b={b:2d} sched={sc:5s}: N={r['N']:4d} has_cycle={r['has_cycle']} max_depth={r['max_depth']}", flush=True)

    ev_dir = Path(__file__).resolve().parent.parent / "evidence"
    (ev_dir / "base10_bulk_independent_dag.json").write_text(
        json.dumps({"base10_L2_9": res_b10, "comparison": comp}, indent=2),
        encoding="utf-8",
    )
    print("\nSaved evidence/base10_bulk_independent_dag.json.", flush=True)


if __name__ == "__main__":
    main()
