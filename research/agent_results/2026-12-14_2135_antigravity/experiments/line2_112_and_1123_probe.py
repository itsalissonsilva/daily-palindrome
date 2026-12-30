"""Line 2: Backward reachability — brute-force validation, 620 control, 10 misclassified
leadone prefixes (1102, 1110, 1122, 1200..1220), 112995410..112995419, and 1123 cycle!
"""
import itertools
import json
import os
from collections import deque

RUN_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def step(n: int) -> int:
    return n + int(str(n)[::-1])


def is_pal(n: int) -> bool:
    s = str(n)
    return s == s[::-1]


def pairs_lsd(n: int) -> list[int]:
    d = [int(c) for c in str(n)][::-1]
    L = len(d)
    return [d[i] + d[L - 1 - i] for i in range(L)]


def forward_k(w: tuple[int, ...], u: int) -> tuple[tuple[int, ...], int, int, int]:
    k = len(w)
    c = 0
    ylo = []
    for i in range(k):
        s = w[i] + c
        ylo.append(s % 10)
        c = s // 10
    a = c
    h = u
    yhi = [0] * k
    for j in range(k):
        i = k - 1 - j
        s = w[i] + h
        yhi[i] = s % 10
        h = s // 10
    g = h
    sh = yhi[k - 1]
    if g == 0:
        return tuple(ylo[i] + yhi[i] for i in range(k)), a, g, sh
    else:
        return tuple([ylo[0] + 1] + [ylo[i] + yhi[i - 1] for i in range(1, k)]), a, g, sh


from functools import lru_cache

@lru_cache(maxsize=200000)
def backward_k_preds(target: tuple[int, ...]) -> tuple[tuple[int, ...], ...]:
    """Exact sound inverse of forward_k(w, u) == target for w in [1..18] x [0..18]^(k-1)."""
    k = len(target)
    preds = set()
    for g in (0, 1):
        def dfs(i, c_in, b_out, s_in, cur):
            if i == k:
                preds.add(tuple(cur))
                return
            t = target[i]
            p_min = 1 if i == 0 else 0
            if g == 0:
                # 2*p = t + 10*(b_out + c_next) - c_in - b_in
                for c_next in (0, 1):
                    for b_in in (0, 1):
                        num = t + 10 * (b_out + c_next) - c_in - b_in
                        if num & 1:
                            continue
                        p = num >> 1
                        if p_min <= p <= 18 and (p + c_in) // 10 == c_next and (p + b_in) // 10 == b_out:
                            cur.append(p)
                            dfs(i + 1, c_next, b_in, 0, cur)
                            cur.pop()
            else:
                y_lo = t - s_in
                if not (0 <= y_lo <= 9):
                    return
                for c_next in (0, 1):
                    p = y_lo + 10 * c_next - c_in
                    if not (p_min <= p <= 18):
                        continue
                    for b_in in (0, 1):
                        if (p + b_in) // 10 == b_out:
                            cur.append(p)
                            dfs(i + 1, c_next, b_in, (p + b_in) % 10, cur)
                            cur.pop()
        dfs(0, 0, g, 1, [])
    return tuple(sorted(preds))


print("=== LINE 2.1: BRUTE-FORCE VALIDATION ON REAL INTEGERS (L=1..5) & 620 CONTROL ===", flush=True)
# Check every real integer n in 1..99999: its k-column view of pairs(n) must be in backward_k_preds(view(pairs(T(n))))
real_missed = 0
for n in range(1, 100000):
    ps = pairs_lsd(n)
    ps2 = pairs_lsd(step(n))
    for k in (2, 3, 4):
        if len(ps) >= k:
            w = tuple(ps[:k])
            t = tuple(ps2[:k])
            if w not in backward_k_preds(t):
                real_missed += 1
                print("  MISS!", n, k, w, t, flush=True)
print(f"Real-integer soundness check (n=1..99999, k=2,3,4): missed={real_missed}", flush=True)

# 620 control: k=5 starting from (6,2,0,a,b) for a,b in 0..9
layer = {(6, 2, 0, a, b) for a in range(10) for b in range(10)}
counts_620 = [len(layer)]
while layer:
    nxt = set()
    for r in layer:
        nxt.update(backward_k_preds(r))
    counts_620.append(len(nxt))
    layer = nxt
print(f"620 control (k=5) layer sizes: {counts_620} (max backward edges={len(counts_620)-2}, total bound={len(counts_620)-1})")
# Verify 19014942070 -> 62003033030026 at step 12
x = 19014942070
for t in range(1, 13):
    x = step(x)
assert x == 62003033030026 and is_pal(x)
print(f"620 sharpness witness verified: 19014942070 -> {x} at step 12.")


print("\n=== LINE 2.2: ALL 10 NON-OVERFLOW 'leadone' PREFIXES (SKIPPED BY P196!) ===")
# Remember: overflow palindromes can ONLY have 4-digit prefix in {1100,1101,1111,1112,1210,1211,1221,1222}.
# So these 10 prefixes CANNOT come from overflow; any palindrome with this prefix must be carry-free!
# Therefore its predecessor's outer 4 pair sums MUST equal [d0, d1, d2, d3]!
non_ov_leadone = [
    (1, 1, 0, 2),
    (1, 1, 1, 0),
    (1, 1, 2, 0),
    (1, 1, 2, 1),
    (1, 1, 2, 2),
    (1, 2, 0, 0),
    (1, 2, 0, 1),
    (1, 2, 0, 2),
    (1, 2, 1, 2),
    (1, 2, 2, 0),
]

def run_bfs_prefix(start_rows: set[tuple[int, ...]], max_depth=35, state_cap=50000):
    layer = set(start_rows)
    seen = set(layer)
    counts = [len(layer)]
    for d in range(1, max_depth + 1):
        nxt = set()
        for r in layer:
            nxt.update(backward_k_preds(r))
        counts.append(len(nxt))
        if not nxt:
            return "TERMINATED", d - 1, len(seen), counts
        if len(seen) + len(nxt) > state_cap:
            return "CAPPED", d, len(seen), counts
        seen.update(nxt)
        layer = nxt
    return "MAX_DEPTH", max_depth, len(seen), counts

for pref in non_ov_leadone:
    for k in (4, 5):
        if k == 4:
            starts = {pref}
        else:
            starts = {pref + (d,) for d in range(10)}
        status, depth, nodes, counts = run_bfs_prefix(starts, max_depth=25, state_cap=30000)
        if status == "TERMINATED":
            print(f"  prefix {''.join(map(str, pref))} (k={k}): TERMINATED! max_edges={depth} (hit bound={depth+1}), total_nodes={nodes}, layers={counts}")
            break
        elif k == 5:
            print(f"  prefix {''.join(map(str, pref))} (k=4,5): {status} at d={depth}, nodes={nodes}, layers={counts[:8]}...")


print("\n=== LINE 2.3: 11299541d (d=0..9) — DEEPER EXPLORATION & CYCLE SEARCH AT k=9 ===")
for d in range(10):
    start = (1, 1, 2, 9, 9, 5, 4, 1, d)
    status, depth, nodes, counts = run_bfs_prefix({start}, max_depth=12, state_cap=40000)
    print(f"  11299541{d}: {status:10s} depth={depth:2d} nodes={nodes:5d} layers={counts[:9]}")


print("\n=== LINE 2.4: ADDRESSING THE REPORTED 1123 CYCLE (k=4..10) ===")
# Check if 1123 has a cycle at k=4,5,6,7,8,9,10!
# Use DFS/BFS with cycle detection in the backward graph from (1,1,2,3) extended by carry-free digits 0..9!
def find_cycle_dfs(start_rows: list[tuple[int, ...]], node_limit=80000):
    """Find a reachable cycle in backward graph using iterative DFS (0=unvisited, 1=on_stack, 2=done)."""
    color = {}
    parent_edge = {}
    visited = 0
    for s in start_rows:
        if s in color:
            continue
        stack = [(s, iter(backward_k_preds(s)))]
        color[s] = 1
        visited += 1
        path = [s]
        while stack:
            if visited > node_limit:
                return "CAPPED", visited, None
            u, it = stack[-1]
            try:
                v = next(it)
                if color.get(v, 0) == 1:
                    # Found cycle!
                    idx = path.index(v)
                    cyc = path[idx:]  # backward order: cyc[0] -> cyc[1] -> ... -> cyc[-1] -> cyc[0]
                    entry = path[: idx + 1]
                    return "CYCLE", visited, (entry, cyc)
                elif color.get(v, 0) == 0:
                    color[v] = 1
                    visited += 1
                    path.append(v)
                    stack.append((v, iter(backward_k_preds(v))))
            except StopIteration:
                color[u] = 2
                stack.pop()
                path.pop()
    return "ACYCLIC", visited, None

def test_lift_one_col(fwd_rows: list[tuple[int, ...]]):
    """Test if a forward sequence of k-rows admits a consistent (k+1)-th column q in 0..18."""
    alive = set(range(19))
    for i in range(len(fwd_rows) - 1):
        w, t = fwd_rows[i], fwd_rows[i + 1]
        edges = []
        for u in (0, 1):
            nw, a, g, sh = forward_k(w, u)
            if nw == t:
                edges.append((u, a, g, sh))
        nxt = set()
        for q in alive:
            for u, a, g, sh in edges:
                for v in (0, 1):
                    if (q + v) // 10 == u:
                        yk = (q + a) % 10
                        qn = (yk + (q + v) % 10) if g == 0 else (yk + sh)
                        nxt.add(qn)
        alive = nxt
        if not alive:
            return False, i + 1
    return True, len(alive)

for k in (4, 5, 6, 7, 8, 9, 10):
    # For k > 4, try carry-free extensions of (1,1,2,3) (just test a few or all for small k)
    if k == 4:
        starts = [(1, 1, 2, 3)]
    elif k == 5:
        starts = [(1, 1, 2, 3, d) for d in range(10)]
    else:
        # Try extending from a surviving start of previous k or a sample
        starts = [(1, 1, 2, 3) + (0,) * (k - 4), (1, 1, 2, 3) + (9,) * (k - 4), (1, 1, 2, 3) + tuple((i * 3) % 10 for i in range(k - 4))]
    st, vis, data = find_cycle_dfs(starts, node_limit=15000)
    if st == "CYCLE":
        entry, cyc = data
        # Forward order of cycle (2 laps to test periodic lifting!)
        cyc_fwd = list(reversed(cyc))
        two_laps = cyc_fwd + cyc_fwd + [cyc_fwd[0]]
        lifts, info = test_lift_one_col(two_laps)
        print(f"  1123 k={k:2d}: CYCLE found! visited={vis}, entry_len={len(entry)-1}, period={len(cyc)}, lifts_to_k+1={lifts} ({info})")
        print(f"    sample cyc[0]={cyc[0]}, entry[0]={entry[0]}")
    else:
        print(f"  1123 k={k:2d}: {st} (visited={vis})")
