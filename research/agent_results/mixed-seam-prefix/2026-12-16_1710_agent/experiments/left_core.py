"""Exact maximal recurrent core of left prefixes in ANY perpetual decimal GS orbit.

For any prefix length L >= 1, a perpetual decimal GS orbit has outer sum 17
before every growth and 8 before every stay (AlternatingGrowth.lean).
In one GS pair (growth + stay), the first L sums p[0..L-1] determine the next
first L sums p'[0..L-1] up to at most TWO right-boundary incoming carry bits:
  - b_in in {0, 1} entering the right end of p[0..L-1] during growth
    (only affects anything if p[L-1] == 9; otherwise ignored!)
  - H_in in {0, 1} entering the right end of q[0..L-1] during stay.

PROOF OF SOUNDNESS (zero false exclusions for ANY width n >= L and ANY clock b >= 1):
Suppose P_t is a full symmetric mirror-sum word of width >= 2L+1 undergoing
one exact GS pair (growth -> stay) with outer sum 17 -> 8 -> 17.
Let p = P_t[0..L-1].
1. In growth:
   f_0..f_{L-1} = scan(p, 0) (exact, lo=0).
   b_0..b_{L-1} = scan(p[::-1], b_in)[::-1], where b_in = b_L in {0, 1}.
   u_j = p_j + f_j - 10*b_j, v_j = p_j + b_j - 10*f_j.
   q_0 = 8 (since p_0=17, b_0=1, u_{-1}=0? Wait: check exact q_0!).
   Wait: in exceptional_dynamics.step(P):
     u, v, d = codes(P)
     q = [x+y for x, y in zip([0]+u, v+[0])]
   For p_0 = 17: f_0 = 1, b_0 = 1 (since 17 > 9 resets both f and b!).
   So u_0 = 17 + 1 - 10 = 8, v_0 = 17 + 1 - 10 = 8.
   Thus q_0 = 0 + v_0 = 8, and for 1 <= j <= L-1: q_j = u_{j-1} + v_j!
   Notice q[0..L-1] depends ONLY on p[0..L-1] and b_in!
2. In stay:
   F_0..F_{L-1} = scan(q[0..L-1], 0) (exact, lo=0).
   H_0..H_{L-1} = scan(q[0..L-1][::-1], H_in)[::-1], where H_in = H_L in {0, 1}.
   Wait: in stay(q, lo=0, hi=H_in):
   At j = L-1, the incoming right stay bit is H_L = H_in!
   So stay(q[0..L-1], lo=0, hi=H_in) computes the EXACT next prefix p'[0..L-1]!
3. Outer sum condition: p'[0] must equal 17.
4. Periodic / perpetual recurrence:
   If A satisfies renewal(A, 24b), then A[0..L-1] repeats every 48b pairs forever.
   Hence A[0..L-1] MUST lie on a directed cycle (in fact in a nontrivial SCC) of
   this exact directed graph G_L!
   Even stronger: A[0..L-1] must lie on a directed cycle of EVEN length (since
   1 frame = 2 pairs, 24b frames = 48b pairs)!
"""
import json
import sys
import time
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT))

from research.exceptional_dynamics import codes, stay


def pair_successors(p):
    """Exact set of possible next L-prefixes after one GS pair (requiring p'[0]==17)."""
    b_choices = (0, 1) if p[-1] == 9 else (0,)
    out = set()
    for b_in in b_choices:
        u, v, _ = codes(list(p), 0, b_in)
        q = [v[0]] + [u[j - 1] + v[j] for j in range(1, len(p))]
        assert q[0] == 8
        for h_in in (0, 1):
            nxt, _, _ = stay(q, 0, h_in)
            if nxt[0] == 17:
                out.add(tuple(nxt))
    return out


def tarjan_nontrivial_sccs(nodes, adj):
    """Iterative Tarjan SCC returning all SCCs that contain at least one edge."""
    index = {}
    low = {}
    on_stack = set()
    stack = []
    cur_idx = 0
    sccs = []

    for start in nodes:
        if start in index:
            continue
        call_stack = [(start, iter(adj.get(start, ())))]
        index[start] = low[start] = cur_idx
        cur_idx += 1
        stack.append(start)
        on_stack.add(start)

        while call_stack:
            v, it = call_stack[-1]
            try:
                w = next(it)
                if w not in index:
                    index[w] = low[w] = cur_idx
                    cur_idx += 1
                    stack.append(w)
                    on_stack.add(w)
                    call_stack.append((w, iter(adj.get(w, ()))))
                elif w in on_stack:
                    if index[w] < low[v]:
                        low[v] = index[w]
            except StopIteration:
                call_stack.pop()
                if call_stack:
                    parent = call_stack[-1][0]
                    if low[v] < low[parent]:
                        low[parent] = low[v]
                if low[v] == index[v]:
                    comp = []
                    while True:
                        w = stack.pop()
                        on_stack.remove(w)
                        comp.append(w)
                        if w == v:
                            break
                    if len(comp) > 1 or (v in adj.get(v, ())):
                        sccs.append(comp)
    return sccs


def compute_core(max_L=6):
    # Start from L=1: {(17,)}
    core = {(17,)}
    results = {}
    for L in range(2, max_L + 1):
        t0 = time.time()
        cands = [p + (d,) for p in sorted(core) for d in range(19)]
        cand_set = set(cands)
        adj = {}
        edge_count = 0
        for p in cands:
            succs = [q for q in pair_successors(p) if q in cand_set]
            if succs:
                adj[p] = succs
                edge_count += len(succs)
        sccs = tarjan_nontrivial_sccs(cands, adj)
        core = set()
        for comp in sccs:
            core.update(comp)
        # Also restrict adj to core to count edges inside core
        core_edges = sum(sum(1 for q in adj.get(p, ()) if q in core) for p in core)
        dt = time.time() - t0
        scc_sizes = sorted([len(c) for c in sccs], reverse=True)
        print(
            f"L={L}: cands={len(cands):,} -> core={len(core):,} "
            f"(ratio={len(core)/len(cands):.4f}, core_edges={core_edges:,}, "
            f"sccs={len(sccs)}, top_scc={scc_sizes[:5]}) [{dt:.2f}s]",
            flush=True,
        )
        results[L] = {
            "L": L,
            "candidates": len(cands),
            "core_size": len(core),
            "core_edges": core_edges,
            "num_sccs": len(sccs),
            "top_scc_sizes": scc_sizes[:10],
            "elapsed_sec": round(dt, 3),
        }
        if L <= 5:
            results[L]["core_sample_or_all"] = [list(x) for x in sorted(core)] if len(core) <= 500 else [list(x) for x in sorted(core)[:50]]
    return results, core


if __name__ == "__main__":
    max_L = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    results, core = compute_core(max_L)
    out_dir = Path(__file__).resolve().parent.parent / "evidence"
    out_path = out_dir / f"left_core_L{max_L}.json"
    out_path.write_text(json.dumps(results, indent=2), encoding="utf-8")
    print(f"Saved {out_path}")
