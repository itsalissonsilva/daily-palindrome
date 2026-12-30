"""Fast exact left-prefix maximal recurrent core (union of nontrivial SCCs) up to L=9+.

Also inspects the SCC structure (e.g. the small 4-node SCC at L=7!) and saves
exact core sets to checkpoints/ for meet-in-the-middle exact search.
"""
import json
import sys
import time
from pathlib import Path

def pair_successors_fast(p):
    """Exact set of next L-prefixes after one GS pair (p[0]==17 -> p'[0]==17)."""
    L = len(p)
    # Forward growth scan (lo=0)
    f_arr = [0] * L
    cf = 0
    for i in range(L):
        x = p[i]
        if x != 9:
            cf = 1 if x > 9 else 0
        f_arr[i] = cf

    b_choices = (0, 1) if p[L - 1] == 9 else (0,)
    out = set()
    for b_in in b_choices:
        # Backward growth scan (hi=b_in)
        b_arr = [0] * L
        cb = b_in
        for i in range(L - 1, -1, -1):
            x = p[i]
            if x != 9:
                cb = 1 if x > 9 else 0
            b_arr[i] = cb

        # q[0] = 8, q[j] = u[j-1] + v[j]
        q = [0] * L
        q[0] = 8
        u_prev = p[0] + f_arr[0] - 10 * b_arr[0]
        for j in range(1, L):
            v_j = p[j] + b_arr[j] - 10 * f_arr[j]
            q[j] = u_prev + v_j
            u_prev = p[j] + f_arr[j] - 10 * b_arr[j]

        # Forward stay scan (lo=0)
        F_arr = [0] * L
        cF = 0
        for i in range(L):
            x = q[i]
            if x != 9:
                cF = 1 if x > 9 else 0
            F_arr[i] = cF

        for h_in in (0, 1):
            H_arr = [0] * L
            cH = h_in
            for i in range(L - 1, -1, -1):
                x = q[i]
                if x != 9:
                    cH = 1 if x > 9 else 0
                H_arr[i] = cH

            # Quick outer check: p'[0] = 2*8 + 0 + H_arr[1] - 10*(0 + 0) = 16 + H_arr[1] == 17 <=> H_arr[1] == 1
            if L >= 2 and H_arr[1] != 1:
                continue
            nxt = [0] * L
            nxt[0] = 17
            for i in range(1, L):
                a_in = F_arr[i - 1]
                b_in_s = H_arr[i + 1] if i + 1 < L else h_in
                nxt[i] = 2 * q[i] + a_in + b_in_s - 10 * (F_arr[i] + H_arr[i])
            out.add(tuple(nxt))
    return out


def tarjan_nontrivial_sccs_int(n_nodes, adj):
    """Iterative Tarjan SCC on integer nodes 0..n_nodes-1."""
    index = [-1] * n_nodes
    low = [0] * n_nodes
    on_stack = bytearray(n_nodes)
    stack = []
    cur_idx = 0
    sccs = []

    for start in range(n_nodes):
        if index[start] != -1:
            continue
        call_stack = [(start, 0)]
        index[start] = low[start] = cur_idx
        cur_idx += 1
        stack.append(start)
        on_stack[start] = 1

        while call_stack:
            v, ei = call_stack[-1]
            nbrs = adj[v]
            if ei < len(nbrs):
                call_stack[-1] = (v, ei + 1)
                w = nbrs[ei]
                if index[w] == -1:
                    index[w] = low[w] = cur_idx
                    cur_idx += 1
                    stack.append(w)
                    on_stack[w] = 1
                    call_stack.append((w, 0))
                elif on_stack[w]:
                    if index[w] < low[v]:
                        low[v] = index[w]
            else:
                call_stack.pop()
                if call_stack:
                    parent = call_stack[-1][0]
                    if low[v] < low[parent]:
                        low[parent] = low[v]
                if low[v] == index[v]:
                    comp = []
                    while True:
                        w = stack.pop()
                        on_stack[w] = 0
                        comp.append(w)
                        if w == v:
                            break
                    if len(comp) > 1 or (v in adj[v]):
                        sccs.append(comp)
    return sccs


def run(max_L=9):
    core = [(17,)]
    ckpt_dir = Path(__file__).resolve().parent.parent / "checkpoints"
    ev_dir = Path(__file__).resolve().parent.parent / "evidence"
    results = {}

    for L in range(2, max_L + 1):
        t0 = time.time()
        cands = [p + (d,) for p in core for d in range(19)]
        idx_map = {p: i for i, p in enumerate(cands)}
        n_nodes = len(cands)
        adj = [[] for _ in range(n_nodes)]
        for i, p in enumerate(cands):
            nbrs = []
            for q in pair_successors_fast(p):
                j = idx_map.get(q)
                if j is not None:
                    nbrs.append(j)
            adj[i] = nbrs
        sccs = tarjan_nontrivial_sccs_int(n_nodes, adj)
        core_ids = set()
        for comp in sccs:
            core_ids.update(comp)
        core = sorted(cands[i] for i in core_ids)
        core_edges = sum(sum(1 for j in adj[i] if j in core_ids) for i in core_ids)
        scc_sizes = sorted([len(c) for c in sccs], reverse=True)
        dt = time.time() - t0
        branch = len(core) / (len(cands) / 19)
        print(
            f"L={L:2d}: cands={n_nodes:9,} -> core={len(core):7,} "
            f"(branch={branch:.3f}, frac_19^L={len(core)/(19**(L-1)):.3e}, "
            f"edges={core_edges:,}, sccs={len(sccs)}, top_scc={scc_sizes[:6]}) [{dt:.2f}s]",
            flush=True,
        )
        # Inspect tiny SCCs!
        small_sccs = [[list(cands[i]) for i in comp] for comp in sccs if len(comp) <= 12]
        if small_sccs:
            print(f"   Small SCCs (<=12): {small_sccs[:3]}", flush=True)
        results[L] = {
            "L": L,
            "candidates": n_nodes,
            "core_size": len(core),
            "branch_factor": round(branch, 4),
            "core_edges": core_edges,
            "num_sccs": len(sccs),
            "top_scc_sizes": scc_sizes[:10],
            "elapsed_sec": round(dt, 3),
        }
        if L in (6, 7, 8) and len(core) <= 100000:
            (ckpt_dir / f"left_core_L{L}.json").write_text(
                json.dumps([list(x) for x in core]), encoding="utf-8"
            )
    (ev_dir / f"left_core_fast_L{max_L}.json").write_text(
        json.dumps(results, indent=2), encoding="utf-8"
    )


if __name__ == "__main__":
    max_L = int(sys.argv[1]) if len(sys.argv) > 1 else 9
    run(max_L)
