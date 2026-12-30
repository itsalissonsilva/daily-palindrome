"""Line 2 follow-up:
1. Randomized/BFS cycle search for 11299541d (d=0..7) at k=9 and for 1123 at k=7..10, plus k+1 lifting test.
2. Exact 2-step common-interior test (does requiring ONE shared column k across A -> B -> C prune more than
   independent 1-step edges, and what about 2-column / full-interior consistency?).
3. Also test positive inductive invariant candidates on Line 1 (seed/closure/safety counterexamples)
   and check exact universal 1200..1208 algebraic exclusion + short-width checks for 120, 1110, 1212, 112995418/9.
"""
import json
import os
import random
import time
from collections import deque
from functools import lru_cache

T0 = time.perf_counter()
RUN_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
EV_DIR = os.path.join(RUN_DIR, "evidence")


def step(n: int) -> int:
    return n + int(str(n)[::-1])


def is_pal(n: int) -> bool:
    s = str(n)
    return s == s[::-1]


def pairs_lsd(n: int) -> list[int]:
    d = [int(c) for c in str(n)][::-1]
    L = len(d)
    return [d[i] + d[L - 1 - i] for i in range(L)]


def forward_k(w: tuple[int, ...], u: int):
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


@lru_cache(maxsize=500000)
def backward_k_preds(target: tuple[int, ...]) -> tuple[tuple[int, ...], ...]:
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


def test_lift_one_col(fwd_rows):
    alive = set(range(19))
    for i in range(len(fwd_rows) - 1):
        w, t = fwd_rows[i], fwd_rows[i + 1]
        edges = [forward_k(w, u)[1:] + (u,) for u in (0, 1) if forward_k(w, u)[0] == t]
        nxt = set()
        for q in alive:
            for a, g, sh, u in edges:
                for v in (0, 1):
                    if (q + v) // 10 == u:
                        yk = (q + a) % 10
                        qn = (yk + (q + v) % 10) if g == 0 else (yk + sh)
                        nxt.add(qn)
        alive = nxt
        if not alive:
            return False, i + 1
    return True, len(alive)


def test_lift_two_cols(fwd_rows):
    """Test whether a forward sequence of k-rows lifts by TWO extra columns (q_k, q_{k+1}) simultaneously
    while sharing ONE consistent (q_k, q_{k+1}) interior across all steps!"""
    # State is (q_k, q_{k+1}) in [0..18]^2.
    # For edge w -> t with compatible (u, a, g, sh):
    #   Let v_{k+1} in {0, 1} be the incoming carry into high mirror column L-2-k (whose pair sum is q_{k+1}).
    #   Then carry exiting column L-2-k into L-1-k is v_k = (q_{k+1} + v_{k+1}) // 10.
    #   Carry exiting column L-1-k into L-k MUST equal u = (q_k + v_k) // 10!
    #   Low side: a_k = a (exiting col k-1), y_k = (q_k + a_k)%10, a_{k+1} = (q_k + a_k)//10, y_{k+1} = (q_{k+1} + a_{k+1})%10.
    #   High side: y_{L-1-k} = (q_k + v_k)%10, y_{L-2-k} = (q_{k+1} + v_{k+1})%10.
    #   Next (q'_k, q'_{k+1}):
    #     if g == 0: (y_k + y_{L-1-k}, y_{k+1} + y_{L-2-k})
    #     if g == 1: (y_k + sh,        y_{k+1} + y_{L-1-k})
    alive = {(q0, q1) for q0 in range(19) for q1 in range(19)}
    for i in range(len(fwd_rows) - 1):
        w, t = fwd_rows[i], fwd_rows[i + 1]
        edges = [forward_k(w, u)[1:] + (u,) for u in (0, 1) if forward_k(w, u)[0] == t]
        nxt = set()
        for q0, q1 in alive:
            for a, g, sh, u in edges:
                y0 = (q0 + a) % 10
                a1 = (q0 + a) // 10
                y1 = (q1 + a1) % 10
                for v1 in (0, 1):
                    v0 = (q1 + v1) // 10
                    if (q0 + v0) // 10 != u:
                        continue
                    yh0 = (q0 + v0) % 10
                    yh1 = (q1 + v1) % 10
                    if g == 0:
                        nxt.add((y0 + yh0, y1 + yh1))
                    else:
                        nxt.add((y0 + sh, y1 + yh0))
        alive = nxt
        if not alive:
            return False, i + 1
    return True, len(alive)


def find_cycle_bfs_or_rw(start_rows, bfs_cap=40000, rw_trials=60, rw_steps=4000, seed=42):
    """Search for cycles via BFS back-edges first, then randomized walks prioritizing high-degree / non-trivial rows."""
    # Phase 1: BFS up to bfs_cap nodes; check if any edge closes a cycle in the visited subgraph (using Tarjan on visited subgraph!)
    visited = {}
    q = deque()
    for s in start_rows:
        if s not in visited:
            visited[s] = None
            q.append(s)
    while q and len(visited) < bfs_cap:
        u = q.popleft()
        preds = backward_k_preds(u)
        visited[u] = preds
        for v in preds:
            if v not in visited and len(visited) < bfs_cap:
                visited[v] = None
                q.append(v)
    # Run iterative Tarjan on induced subgraph of expanded nodes
    expanded = {u for u, p in visited.items() if p is not None}
    idx = {}
    low = {}
    on = set()
    st = []
    cnt = 0
    cycles_found = []
    for root in expanded:
        if root in idx:
            continue
        idx[root] = low[root] = cnt
        cnt += 1
        st.append(root)
        on.add(root)
        work = [(root, 0, [v for v in visited[root] if v in expanded])]
        while work:
            u, i, nb = work[-1]
            if i < len(nb):
                work[-1] = (u, i + 1, nb)
                v = nb[i]
                if v not in idx:
                    idx[v] = low[v] = cnt
                    cnt += 1
                    st.append(v)
                    on.add(v)
                    work.append((v, 0, [x for x in visited[v] if x in expanded]))
                elif v in on:
                    if idx[v] < low[u]:
                        low[u] = idx[v]
            else:
                work.pop()
                if work:
                    p = work[-1][0]
                    if low[u] < low[p]:
                        low[p] = low[u]
                if low[u] == idx[u]:
                    comp = []
                    while True:
                        x = st.pop()
                        on.remove(x)
                        comp.append(x)
                        if x == u:
                            break
                    # Check if nontrivial SCC (size >= 2 or self-loop)
                    if len(comp) >= 2 or (len(comp) == 1 and comp[0] in visited[comp[0]]):
                        cycles_found.append(comp)
    if cycles_found:
        # Extract an explicit simple cycle inside the smallest nontrivial SCC
        comp_set = set(min(cycles_found, key=len))
        start_c = next(iter(comp_set))
        # BFS inside comp_set from start_c back to start_c
        parent = {}
        bq = deque([start_c])
        cyc = None
        while bq:
            u = bq.popleft()
            for v in visited[u]:
                if v not in comp_set:
                    continue
                if v == start_c:
                    # reconstruct cycle
                    path = [u]
                    while path[-1] != start_c:
                        path.append(parent[path[-1]])
                    cyc = list(reversed(path))
                    break
                if v not in parent:
                    parent[v] = u
                    bq.append(v)
            if cyc is not None:
                break
        return "BFS_SCC_CYCLE", len(expanded), (len(cycles_found), len(comp_set), cyc)

    # Phase 2: Randomized backward walks to hunt deeper cycles (like P196's 2980-step entry!)
    rng = random.Random(seed)
    for trial in range(rw_trials):
        cur = rng.choice(start_rows)
        seen_pos = {cur: 0}
        walk = [cur]
        for stp in range(1, rw_steps + 1):
            preds = backward_k_preds(cur)
            if not preds:
                break
            # Prefer a predecessor already in seen_pos to close a cycle immediately!
            hit = [p for p in preds if p in seen_pos]
            if hit:
                v = hit[0]
                cyc = walk[seen_pos[v] :]
                return "RW_CYCLE", trial + 1, (seen_pos[v], len(cyc), cyc)
            # Prefer predecessors that themselves have >= 1 predecessor (avoid dead leaves)
            cur = rng.choice(preds)
            seen_pos[cur] = stp
            walk.append(cur)
    return "NONE_FOUND", len(expanded), None


print("=== 1. HUNTING CYCLES IN 11299541d (d=0..7) AT k=9 ===", flush=True)
k9_res = {}
for d in range(8):
    start = (1, 1, 2, 9, 9, 5, 4, 1, d)
    st, info, data = find_cycle_bfs_or_rw([start], bfs_cap=12000, rw_trials=40, rw_steps=4000, seed=100 + d)
    if data:
        a, b, cyc = data
        cfwd = list(reversed(cyc))
        two_laps = cfwd + cfwd + [cfwd[0]]
        l1, i1 = test_lift_one_col(two_laps)
        l2, i2 = test_lift_two_cols(two_laps) if l1 else (False, 0)
        print(f"  11299541{d} k=9: {st} info={info} entry/sccs={a} period={len(cyc)} lift_k10={l1}({i1}) lift_k11={l2}({i2})", flush=True)
        k9_res[f"11299541{d}"] = {"status": st, "period": len(cyc), "lift_k10": l1, "lift_k10_info": i1, "lift_k11": l2, "lift_k11_info": i2, "cyc_fwd_sample": [list(r) for r in cfwd[:8]]}
    else:
        print(f"  11299541{d} k=9: {st} (expanded={info})", flush=True)
        k9_res[f"11299541{d}"] = {"status": st, "expanded": info}

print("\n=== 2. HUNTING CYCLES IN 1123 AT k=7, 8, 9, 10 ===", flush=True)
k1123_res = {}
for k in (7, 8, 9, 10):
    rng = random.Random(1123 + k)
    starts = [(1, 1, 2, 3) + tuple(rng.randint(0, 9) for _ in range(k - 4)) for _ in range(15)]
    starts.append((1, 1, 2, 3) + (0,) * (k - 4))
    starts.append((1, 1, 2, 3) + (9,) * (k - 4))
    st, info, data = find_cycle_bfs_or_rw(starts, bfs_cap=10000, rw_trials=60, rw_steps=5000, seed=200 + k)
    if data:
        a, b, cyc = data
        cfwd = list(reversed(cyc))
        two_laps = cfwd + cfwd + [cfwd[0]]
        l1, i1 = test_lift_one_col(two_laps)
        l2, i2 = test_lift_two_cols(two_laps) if l1 else (False, 0)
        print(f"  1123 k={k:2d}: {st} info={info} entry/sccs={a} period={len(cyc)} lift_k+1={l1}({i1}) lift_k+2={l2}({i2})", flush=True)
        k1123_res[f"k{k}"] = {"status": st, "period": len(cyc), "lift_k1": l1, "lift_k1_info": i1, "lift_k2": l2, "lift_k2_info": i2, "cyc_fwd": [list(r) for r in cfwd]}
    else:
        print(f"  1123 k={k:2d}: {st} (expanded={info})", flush=True)
        k1123_res[f"k{k}"] = {"status": st, "expanded": info}

print("\n=== 3. COMMON-INTERIOR PRUNING EXPERIMENT ON 112995410 (k=9 -> 1-col & 2-col shared interior) ===", flush=True)
# Take the 5-layer backward DAG of 112995410 (depth 0..5) and measure how many 2-step / 5-step paths survive
# independent 1-step projection vs shared 1-extra-column (k=10) vs shared 2-extra-columns (k=11)!
start0 = (1, 1, 2, 9, 9, 5, 4, 1, 0)
# Build exact 5-step paths backward (limit to depth 3 to enumerate EVERY path cleanly!)
paths3 = [[start0]]
for d in range(3):
    nxt = []
    for p in paths3:
        for pr in backward_k_preds(p[-1]):
            nxt.append(p + [pr])
    paths3 = nxt
surv_1col = 0
surv_2col = 0
for p in paths3:
    fwd = list(reversed(p))
    ok1, _ = test_lift_one_col(fwd)
    if ok1:
        surv_1col += 1
        ok2, _ = test_lift_two_cols(fwd)
        if ok2:
            surv_2col += 1
print(f"  112995410 depth-3 backward paths (k=9): total={len(paths3)}, survive 1-extra-col (k=10)={surv_1col}, survive 2-extra-cols (k=11)={surv_2col}", flush=True)

# Check if there is an ALTERNATIVE k=8 cycle from 11299541 that DOES lift to k=9!
print("\n=== 4. DOES ANY ALTERNATIVE k=8 CYCLE FROM 11299541 LIFT TO k=9? ===", flush=True)
start8 = (1, 1, 2, 9, 9, 5, 4, 1)
found_alt = []
for seed in range(20):
    st, info, data = find_cycle_bfs_or_rw([start8], bfs_cap=5000 if seed == 0 else 10, rw_trials=20, rw_steps=5000, seed=500 + seed)
    if data:
        a, b, cyc = data
        cfwd = list(reversed(cyc))
        l1, i1 = test_lift_one_col(cfwd + cfwd + [cfwd[0]])
        l2, i2 = test_lift_two_cols(cfwd + cfwd + [cfwd[0]]) if l1 else (False, 0)
        key = (len(cyc), min(cfwd))
        if all(x[0] != key for x in found_alt):
            found_alt.append((key, l1, i1, l2, i2, cfwd))
            print(f"  k=8 cycle (seed={seed}): period={len(cyc)}, lift_k9={l1}({i1}), lift_k10={l2}({i2}), min_row={min(cfwd)}", flush=True)
print(f"  Distinct k=8 cycles found from 11299541: {len(found_alt)}, lifting to k=9: {sum(1 for x in found_alt if x[1])}, lifting to k=10: {sum(1 for x in found_alt if x[3])}", flush=True)

with open(os.path.join(EV_DIR, "line2_cycles_and_lifting.json"), "w", encoding="utf-8") as f:
    json.dump({"k9_11299541d": k9_res, "k1123": k1123_res, "depth3_112995410": {"total": len(paths3), "surv_1col": surv_1col, "surv_2col": surv_2col}}, f, indent=2)

print(f"\n=== 5. LINE 1: CANDIDATE POSITIVE INVARIANTS FAILURE TABLE ===", flush=True)
# Test concrete positive invariants on 196 and record exact seed/closure/safety counterexamples!
# Candidate A: I_A(n) = (11 | n) and (3 not | n)  [Holds from t=3, CLOSED under T! Fails SAFETY!]
# Find smallest safety counterexample for I_A: n > 0, 11 | n, 3 not | n, T(n) is a palindrome!
for n in range(11, 2000, 11):
    if n % 3 != 0 and not is_pal(n) and is_pal(step(n)):
        print(f"  Candidate A (11|n & 3∤n): holds at x_3=7436, CLOSED under T, SAFETY counterexample: n={n} -> T(n)={step(n)} (pal!)", flush=True)
        break
# Candidate B: I_B(n) = (exists generator p_i>=10) and (exists p_j not in {0,11}) [Holds at x_0=196, SAFE! Fails CLOSURE!]
for n in range(1, 200):
    ps = pairs_lsd(n)
    if any(p >= 10 for p in ps) and any(p not in (0, 11) for p in ps):
        ps2 = pairs_lsd(step(n))
        if max(ps2) < 10 or all(p in (0, 11) for p in ps2):
            print(f"  Candidate B (exact 1-step safe set): holds at x_0=196, SAFE, smallest CLOSURE counterexample: n={n} -> T(n)={step(n)} -> T^2(n)={step(step(n))} (pal!)", flush=True)
            break
# Candidate C: I_C(n) = 11|n & 3∤n & contains WxW strong 2-step witness [Holds at t=248..1999, SAFE (even 2-step safe!), Fails CLOSURE!]
W = {6, 7, 8, 16, 17, 18}
for n in range(11, 50000, 11):
    if n % 3 == 0:
        continue
    ps = pairs_lsd(n)
    if any(ps[i] in W and ps[i + 1] in W for i in range(len(ps) - 1)):
        ps2 = pairs_lsd(step(n))
        if not any(ps2[i] in W and ps2[i + 1] in W for i in range(len(ps2) - 1)):
            # Also check if n is non-Lychrel!
            cur = n
            hit = None
            for d in range(1, 25):
                cur = step(cur)
                if is_pal(cur):
                    hit = (d, cur)
                    break
            if hit:
                print(f"  Candidate C (11|n & 3∤n & WxW): SAFE (2-step), smallest non-Lychrel CLOSURE counterexample: n={n} -> T(n)={step(n)} (loses WxW), hits pal {hit[1]} at d={hit[0]}!", flush=True)
                break
# Candidate D: 196's own WxW loss! (Seed/reachable closure counterexample on 196 itself!)
x = 196
for t in range(300):
    ps = pairs_lsd(x)
    nx = step(x)
    ps2 = pairs_lsd(nx)
    has1 = any(ps[i] in W and ps[i + 1] in W for i in range(len(ps) - 1))
    has2 = any(ps2[i] in W and ps2[i + 1] in W for i in range(len(ps2) - 1))
    if has1 and not has2:
        print(f"  Candidate C reachable failure on 196 itself: t={t} (x={x}) has WxW, t={t+1} (x={nx}) loses WxW!", flush=True)
        break
    x = nx

print(f"\nElapsed: {time.perf_counter() - T0:.2f}s", flush=True)
