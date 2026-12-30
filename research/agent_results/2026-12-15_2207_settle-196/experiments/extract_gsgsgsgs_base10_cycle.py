"""EXTRACT SHORTEST DIRECTED CYCLES IN BASE-10 `GSGSGSGS`!

We just discovered that out of ALL 76 valid cyclic schedules of period 2 <= L <= 9 in Base 10,
75/76 are strictly acyclic finite DAGs (max depth <= 16), while ONE SINGLE SCHEDULE — `GSGSGSGS` —
contains a massive cyclic component (230,848 cycle nodes out of 244,784 reachable states)!

This script:
  1. Finds the SHORTEST directed cycles (period p = 1, 2, 3, 4, 5, 6, 8, ...) inside the reachable
     graph R(GSGSGSGS) in Base 10!
  2. Reconstructs the EXACT outer prefix A and repeating bulk B of the cleanest cycles!
  3. Checks whether the bulk B avoids F at all 8 steps (or if A avoids F at all 8 steps!)!
  4. Tests directly on actual finite decimal rows `A + B*20 + rev(A)` whether T^8(row) reproduces
     A + B^k on the outer half!
"""

from __future__ import annotations

from collections import deque
import json
from pathlib import Path
import time
from typing import Dict, List, Optional, Set, Tuple


def main() -> None:
    t0 = time.perf_counter()
    b = 10
    sched = "GSGSGSGS"
    T = 8
    gs = [1, 0, 1, 0, 1, 0, 1, 0]
    init_st = tuple((0, gs[t], 1 if gs[t] == 1 else -1) for t in range(T))

    def transitions(st, is_col0: bool) -> List[Tuple[Tuple[int, ...], tuple]]:
        out = []
        a0_start = 1 if is_col0 else 0
        for a0 in range(a0_start, 19):
            stack = [(0, a0, (a0,), ())]
            while stack:
                t, at, a_hist, nst_acc = stack.pop()
                if is_col0 and at == 0:
                    continue
                c_lo, c_hi_need, prev_hi = st[t]
                lo_s = at + c_lo
                lo_d = lo_s % 10
                c_lo_nxt = lo_s // 10
                g = gs[t]
                for c_hi_in in (0, 1):
                    hi_s = at + c_hi_in
                    if hi_s // 10 != c_hi_need:
                        continue
                    hi_d = hi_s % 10
                    anxt = (lo_d + prev_hi) if g == 1 else (lo_d + hi_d)
                    if anxt > 18:
                        continue
                    nt = (c_lo_nxt, c_hi_in, hi_d if g == 1 else -1)
                    if t + 1 == T:
                        if anxt == a0:
                            out.append((a_hist, nst_acc + (nt,)))
                    else:
                        stack.append((t + 1, anxt, a_hist + (anxt,), nst_acc + (nt,)))
        return out

    # Step 1: BFS build full graph with parent pointers (shortest path from init_st) AND adjacency!
    ids: Dict[tuple, int] = {}
    states: List[tuple] = []
    parent: List[Tuple[Optional[int], Tuple[int, ...]]] = []
    adj: List[List[Tuple[int, Tuple[int, ...]]]] = []
    q = deque()

    for a_vec, dst in transitions(init_st, True):
        if dst not in ids:
            vid = len(states)
            ids[dst] = vid
            states.append(dst)
            parent.append((None, a_vec))
            adj.append([])
            q.append(vid)

    while q:
        u = q.popleft()
        seen_dst: Dict[int, Tuple[int, ...]] = {}
        for a_vec, dst in transitions(states[u], False):
            vid = ids.get(dst)
            if vid is None:
                vid = len(states)
                ids[dst] = vid
                states.append(dst)
                parent.append((u, a_vec))
                adj.append([])
                q.append(vid)
            if vid not in seen_dst:
                seen_dst[vid] = a_vec
                adj[u].append((vid, a_vec))

    N = len(states)
    print(f"Built full R(GSGSGSGS): N={N} states ({time.perf_counter()-t0:.2f}s)", flush=True)

    # Step 2: Check self-loops (period 1!) and short cycles (period 2, 3, 4, 5, 6)!
    # First check period 1 (self-loops u -> u)!
    self_loops = []
    for u in range(N):
        for v, av in adj[u]:
            if v == u:
                self_loops.append((u, av))
    print(f"  Period-1 self-loops in R(GSGSGSGS): {len(self_loops)}", flush=True)
    for u, av in self_loops[:10]:
        print(f"    SELF-LOOP u={u}: bulk_col={av} st={states[u]}", flush=True)

    # Check period-2 cycles (u -> v -> u)!
    adj_dict = [{v: av for v, av in adj[u]} for u in range(N)]
    p2_cycles = []
    for u in range(N):
        for v, av1 in adj[u]:
            if v > u and u in adj_dict[v]:
                p2_cycles.append((u, v, av1, adj_dict[v][u]))
                if len(p2_cycles) >= 20:
                    break
        if len(p2_cycles) >= 20:
            break
    print(f"  Period-2 cycles found (capped at 20): {len(p2_cycles)}", flush=True)
    for u, v, a1, a2 in p2_cycles[:5]:
        print(f"    P2 cycle: col0={a1}, col1={a2}", flush=True)

    # Compute SCCs via iterative Tarjan to find the SMALLEST non-trivial SCCs (and shortest cycles)!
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
                    par = call_stack[-1][0]
                    if lowlink[v] < lowlink[par]:
                        lowlink[par] = lowlink[v]
                if lowlink[v] == index[v]:
                    comp = []
                    while True:
                        w = stack.pop()
                        on_stack[w] = False
                        comp.append(w)
                        if w == v:
                            break
                    sccs.append(comp)

    nontriv = [c for c in sccs if len(c) > 1 or any(v == c[0] for v, _ in adj[c[0]])]
    nontriv.sort(key=len)
    print(f"\n  Non-trivial SCCs in R(GSGSGSGS): {len(nontriv)} | sizes={[len(c) for c in nontriv[:20]]}", flush=True)

    # For each of the smallest SCCs (and also the shortest cycle in the largest SCC!), reconstruct A and B!
    def reconstruct_prefix(u: int) -> List[Tuple[int, ...]]:
        path = []
        cur: Optional[int] = u
        while cur is not None:
            prev, av = parent[cur]
            path.append(av)
            cur = prev
        path.reverse()
        return path

    def find_shortest_cycle_from(start_u: int, max_d: int = 20) -> Optional[List[Tuple[int, ...]]]:
        par_c: Dict[int, Tuple[Optional[int], Tuple[int, ...]]] = {}
        cq = deque()
        for v, av in adj[start_u]:
            if v == start_u:
                return [av]
            par_c[v] = (None, av)
            cq.append((v, 1))
        while cq:
            u, d = cq.popleft()
            if d >= max_d:
                continue
            for v, av in adj[u]:
                if v == start_u:
                    cyc = [av]
                    cur: Optional[int] = u
                    while cur is not None:
                        p, a = par_c[cur]
                        cyc.append(a)
                        cur = p
                    cyc.reverse()
                    return cyc
                if v not in par_c:
                    par_c[v] = (u, av)
                    cq.append((v, d + 1))
        return None

    extracted = []
    sample_nodes = []
    for comp in nontriv[:10]:
        # Pick node with minimum BFS depth (smallest id!)
        sample_nodes.append((len(comp), min(comp)))
    for scc_sz, u0 in sample_nodes:
        cyc = find_shortest_cycle_from(u0, max_d=120)
        if cyc is None:
            print(f"    SCC size={scc_sz} node={u0}: no cycle <= 120 from u0", flush=True)
            continue
        pref = reconstruct_prefix(u0)
        # Convert prefix and cycle into step-0 row A and B!
        A0 = [col[0] for col in pref]
        B0 = [col[0] for col in cyc]
        # Verify on an actual long finite row: r = A0 + B0*10 + rev(A0)!!
        r = A0 + B0 * 10 + A0[::-1]
        actual_sched = []
        hit_F_steps = []
        for step_i in range(8):
            if all(v <= 9 for v in r):
                hit_F_steps.append(step_i)
            W = len(r)
            y = [0] * (W + 1)
            c = 0
            for idx in range(W):
                s = r[idx] + c
                y[idx] = s % 10
                c = s // 10
            if c == 1:
                y[W] = 1
                W2 = W + 1
                actual_sched.append("G")
            else:
                W2 = W
                actual_sched.append("S")
            r = [y[idx] + y[W2 - 1 - idx] for idx in range(W2)]
        expected_prefix = A0 + B0 * 4
        match_ok = (r[: len(expected_prefix)] == expected_prefix) and ("".join(actual_sched) == "GSGSGSGS")
        print(
            f"    *** CYCLE FOUND *** SCC_sz={scc_sz:6d} | len(A)={len(A0):2d}, len(B)={len(B0):2d} | "
            f"VERIFIED_T8={match_ok} sched={''.join(actual_sched)} hit_F={hit_F_steps}",
            flush=True,
        )
        print(f"      A0 = {A0}", flush=True)
        print(f"      B0 = {B0}", flush=True)
        # Check if ANY of the 8 steps has max(A_t + B_t) <= 9!
        step_max_A = [max(col[t] for col in pref) for t in range(T)]
        step_max_B = [max(col[t] for col in cyc) for t in range(T)]
        print(f"      step_max_A = {step_max_A} | step_max_B = {step_max_B}", flush=True)
        extracted.append({
            "scc_size": scc_sz, "len_A": len(A0), "len_B": len(B0),
            "verified_T8": match_ok, "actual_sched": "".join(actual_sched),
            "hit_F_steps": hit_F_steps, "A0": A0, "B0": B0,
            "step_max_A": step_max_A, "step_max_B": step_max_B,
            "prefix_all_8_steps": [[col[t] for col in pref] for t in range(T)],
            "bulk_all_8_steps": [[col[t] for col in cyc] for t in range(T)],
        })

    ev_dir = Path(__file__).resolve().parent.parent / "evidence"
    (ev_dir / "base10_gsgsgsgs_cycles.json").write_text(
        json.dumps({"N": N, "num_sccs": len(nontriv), "scc_sizes": [len(c) for c in nontriv], "extracted": extracted}, indent=2),
        encoding="utf-8",
    )
    print("\nSaved evidence/base10_gsgsgsgs_cycles.json.", flush=True)


if __name__ == "__main__":
    main()
