"""
Exhaustive Exploration A1: Case II (Overflow / Special Palindrome) Backward Dynamics.

Key mathematical discovery to test and extend:
If z = T(y) is a Special (overflow) palindrome and y = T(x), then:
1. x -> y is non-overflowing (g = 0).
2. Carry sequence c_0, c_1, ..., c_L of x -> y satisfies:
   - c_0 = 0, c_1 = 0, c_2 = 1, c_{L-1} = 1, c_L = 0
   - c_{i+1} = c_{L-i} for all 0 <= i < L  (so c_1..c_L is palindromic)
   - No '101' substring in c_0..c_L
   - p_i(x) is UNIQUELY determined by (c_i, c_{i+1}, c_{i+2}):
       000->0, 001->5, 100->5, 010->10, 011->15, 110->15, 111->9, 101->FORBIDDEN.

We investigate:
Part 1: Verify this exact SFT characterization on all x in 1..200,000 whose T^2(x) is Special.
Part 2: Exact backward outer-k-column graph starting from ALL valid Special-predecessor prefixes
        (both from y directly [Special pairs in {0,11}] and from x [the Fibonacci SFT]).
        Check for k = 2..10: does the backward graph terminate (acyclic), or what exact cycles exist?
        Crucially: separate PALINDROMIC cycles (from already-palindromic ancestors like 1001->2002->4004->8008)
        from NON-PALINDROMIC cycles!
Part 3: Exact INTERIOR block backward reachability into the Special SFT:
        Which width-w interior blocks B can map in 1, 2, 3, ... steps into the Special SFT?
        Does the set of valid interior blocks shrink or collapse?
Part 4: Exhaustive search for deepest first-hit overflow palindromes (and check if any non-palindromic
        orbit hits Special after >= 6 steps, or if 196 can EVER enter the k-column Special backward cone!).
"""
from functools import lru_cache
import json
import time

def rev(n: int) -> int:
    return int(str(n)[::-1])

def T(n: int) -> int:
    return n + rev(n)

def is_pal(n: int) -> bool:
    s = str(n)
    return s == s[::-1]

def pair_sums(n: int):
    ds = [int(c) for c in str(n)[::-1]]  # LSD first
    L = len(ds)
    return [ds[i] + ds[L - 1 - i] for i in range(L)]

def is_special(n: int) -> bool:
    ps = pair_sums(n)
    return all(p in (0, 11) for p in ps)

def is_free(n: int) -> bool:
    ps = pair_sums(n)
    return all(p < 10 for p in ps)

# --- PART 1: Verify exact SFT characterization ---
print("=== PART 1: Verifying Exact 2-Step Special SFT Characterization ===", flush=True)
SFT_MAP = {
    (0, 0, 0): 0,
    (0, 0, 1): 5,
    (1, 0, 0): 5,
    (0, 1, 0): 10,
    (0, 1, 1): 15,
    (1, 1, 0): 15,
    (1, 1, 1): 9,
}

def check_sft_x(x: int):
    ps = pair_sums(x)
    L = len(ps)
    c = [0] * (L + 1)
    for i in range(L):
        c[i + 1] = (ps[i] + c[i]) // 10
    if c[L] != 0:
        return False, "overflow"
    if L >= 2 and (c[1] != 0 or c[2] != 1):
        return False, f"boundary c1={c[1]} c2={c[2]}"
    for i in range(L):
        if c[i + 1] != c[L - i]:
            return False, f"nonsym carry at {i}"
    for i in range(L - 1):
        trip = (c[i], c[i + 1], c[i + 2])
        if trip not in SFT_MAP or SFT_MAP[trip] != ps[i]:
            return False, f"bad trip {trip} vs p={ps[i]} at {i}"
    return True, "ok"

special_count = 0
sft_mismatches = 0
for x in range(1, 200001):
    y = T(x)
    if is_special(y):
        special_count += 1
        ok, msg = check_sft_x(x)
        if not ok:
            sft_mismatches += 1
            print(f"MISMATCH x={x}, y={y}, z={T(y)}: {msg}")
print(f"Checked x=1..200000: found {special_count} with Special(T(x)), SFT mismatches = {sft_mismatches}", flush=True)

# --- Fast exact backward projection (same as Projection.project) ---
@lru_cache(maxsize=None)
def backward_k_preds(target: tuple) -> tuple:
    k = len(target)
    res = set()
    # g = 0
    def dfs0(i, c_in, b_out, acc):
        if i == k:
            res.add(tuple(acc))
            return
        t = target[i]
        p_min = 1 if i == 0 else 0
        for c_next in (0, 1):
            for b_in in (0, 1):
                num = t + 10 * (b_out + c_next) - c_in - b_in
                if num < 0 or (num & 1):
                    continue
                p = num >> 1
                if p < p_min or p > 18:
                    continue
                if (p + c_in) // 10 != c_next:
                    continue
                if (p + b_in) // 10 != b_out:
                    continue
                if (p + c_in) % 10 + (p + b_in) % 10 != t:
                    continue
                acc.append(p)
                dfs0(i + 1, c_next, b_in, acc)
                acc.pop()
    dfs0(0, 0, 0, [])

    # g = 1
    def dfs1(i, c_in, b_out, s_in, acc):
        if i == k:
            res.add(tuple(acc))
            return
        t = target[i]
        y_lo = t - s_in
        if y_lo < 0 or y_lo > 9:
            return
        p_min = 1 if i == 0 else 0
        for c_next in (0, 1):
            p = y_lo + 10 * c_next - c_in
            if p < p_min or p > 18:
                continue
            if (p + c_in) // 10 != c_next:
                continue
            for b_in in (0, 1):
                if (p + b_in) // 10 != b_out:
                    continue
                y_hi = (p + b_in) % 10
                acc.append(p)
                dfs1(i + 1, c_next, b_in, y_hi, acc)
                acc.pop()
    dfs1(0, 0, 1, 1, [])
    return tuple(sorted(res))

def project_row(w, u):
    k = len(w)
    lo = [0] * (k + 1)
    for i in range(k):
        lo[i + 1] = (w[i] + lo[i]) // 10
    hi = [u] + [0] * k
    for i in range(k):
        hi[i + 1] = (w[k - 1 - i] + hi[i]) // 10
    g = hi[k]
    out = []
    for i in range(k):
        ylo = (w[i] + lo[i]) % 10
        if g == 0:
            yhi = (w[i] + hi[k - 1 - i]) % 10
        else:
            if i == 0:
                yhi = 1
            else:
                yhi = (w[i - 1] + hi[k - i]) % 10
        out.append(ylo + yhi)
    return tuple(out)

# Generate all valid length-k prefixes of p(x) from the Special SFT:
# c_0 = 0, c_1 = 0, c_2 = 1, and no '101' in (c_0, c_1, ..., c_{k+1})
def gen_special_x_prefixes(k: int):
    # Need c_0..c_{k+1}, length k+2, starting with [0, 0, 1]
    res = set()
    def dfs(cs):
        if len(cs) == k + 2:
            row = tuple(SFT_MAP[(cs[i], cs[i+1], cs[i+2])] for i in range(k))
            res.add(row)
            return
        for nxt in (0, 1):
            if len(cs) >= 2 and cs[-2] == 1 and cs[-1] == 0 and nxt == 1:
                continue
            cs.append(nxt)
            dfs(cs)
            cs.pop()
    dfs([0, 0, 1])
    return sorted(res)

# Also generate all valid length-k Special rows of y directly: p_0=11, p_i in {0, 11}
def gen_special_y_prefixes(k: int):
    res = []
    def dfs(acc):
        if len(acc) == k:
            res.append(tuple(acc))
            return
        for v in (0, 11):
            acc.append(v)
            dfs(acc)
            acc.pop()
    dfs([11])
    return res

print("\n=== PART 2: Exact Backward Graph from ALL Special(y) / SFT(x) Prefixes ===", flush=True)
# Check: does backward_k_preds(Special_y) equal SFT_x? (Wait: SFT_x also knows c_0=0,c_1=0,c_2=1, symmetry!)
for k in range(2, 9):
    y_rows = gen_special_y_prefixes(k)
    x_sft = set(gen_special_x_prefixes(k))
    x_from_y = set()
    for yr in y_rows:
        for pr in backward_k_preds(yr):
            x_from_y.add(pr)
    print(f"k={k}: |Special_y|={len(y_rows)}, |SFT_x|={len(x_sft)}, |preds(Special_y)|={len(x_from_y)}, SFT_x <= preds(Special_y)? {x_sft.issubset(x_from_y)}", flush=True)

# Now do backward BFS from SFT_x for k = 2..8, and ALSO check:
# (a) Full backward graph (including all nodes)
# (b) Backward graph RESTRICTED to NON-PALINDROMIC nodes (i.e., excluding Free rows where all p_i < 10 and Special rows where all p_i in {0,11}!)
# WAIT A SECOND! If an orbit hits a Free row or Special row BEFORE hitting our target, it might have ALREADY hit a palindrome — wait:
# a row with all p_i < 10 does NOT guarantee the whole number is Free (interior could have >= 10!).
# So for SOUNDNESS on arbitrary integers, we CANNOT exclude rows with all p_i < 10, UNLESS we just want to inspect what cycles exist!
# Let's inspect BOTH the full backward graph AND see what cycles exist in it!

def analyze_backward_cone(name, seeds, k, max_nodes=30000):
    visited = set(seeds)
    depth = {s: 0 for s in seeds}
    adj_back = {}  # u -> list of predecessors
    frontier = list(seeds)
    d = 0
    capped = False
    while frontier:
        d += 1
        nxt = []
        for u in frontier:
            ps = backward_k_preds(u)
            adj_back[u] = ps
            for p in ps:
                if p not in visited:
                    visited.add(p)
                    depth[p] = d
                    nxt.append(p)
                    if len(visited) >= max_nodes:
                        capped = True
                        break
            if capped:
                break
        if capped:
            break
        frontier = nxt
    if not capped:
        # Compute SCCs / cycles using Tarjan / Kahn topological sort
        # Edge: p -> u (forward)
        indeg_back = {}  # number of predecessors of u
        rev_edges = {u: [] for u in visited}
        for u, ps in adj_back.items():
            for p in ps:
                rev_edges[p].append(u)
        # Kahn from nodes with 0 predecessors (sources in forward graph)
        rem_preds = {u: len(adj_back[u]) for u in visited}
        rank = {}
        q = [u for u in visited if rem_preds[u] == 0]
        for u in q:
            rank[u] = 0
        idx = 0
        while idx < len(q):
            u = q[idx]; idx += 1
            for v in rev_edges[u]:
                rem_preds[v] -= 1
                if rem_preds[v] == 0:
                    rank[v] = max((rank[p] for p in adj_back[v]), default=-1) + 1
                    q.append(v)
        cyclic_nodes = [u for u in visited if u not in rank]
        print(f"[{name} k={k}] COMPLETE! nodes={len(visited)}, max_bfs_depth={d-1}, cyclic_nodes={len(cyclic_nodes)}", flush=True)
        if not cyclic_nodes:
            max_seed_rank = max(rank[s] for s in seeds)
            print(f"   ACYCLIC!! max seed rank = {max_seed_rank} (UNIVERSALLY EXCLUDED after {max_seed_rank+2} steps!)", flush=True)
        else:
            # Find shortest cycles among cyclic_nodes
            cyc_set = set(cyclic_nodes)
            # Find a few simple cycles
            found_cycles = []
            seen_in_cyc = set()
            for start in sorted(cyc_set):
                if start in seen_in_cyc:
                    continue
                # BFS in forward edges restricted to cyc_set to find shortest cycle containing start
                # Wait: better, DFS on back edges restricted to cyc_set
                path = [start]
                pos = {start: 0}
                cur = start
                while True:
                    cands = [p for p in adj_back[cur] if p in cyc_set]
                    if not cands:
                        break
                    nxt_node = cands[0]
                    if nxt_node in pos:
                        cyc = path[pos[nxt_node]:][::-1]  # forward order
                        found_cycles.append(cyc)
                        seen_in_cyc.update(cyc)
                        break
                    pos[nxt_node] = len(path)
                    path.append(nxt_node)
                    cur = nxt_node
                if len(found_cycles) >= 8:
                    break
            print(f"   Sample cycles (forward order): {len(found_cycles)} shown:", flush=True)
            for cyc in found_cycles[:8]:
                all_free = all(all(x < 10 for x in r) for r in cyc)
                print(f"     len={len(cyc)}, all_prefix_free={all_free}, rows={cyc[:4]}{'...' if len(cyc)>4 else ''}", flush=True)
        return visited, adj_back, cyclic_nodes
    else:
        print(f"[{name} k={k}] CAPPED at {len(visited)} nodes (depth {d})", flush=True)
        return visited, adj_back, None

# Test SFT_x for k = 2, 3, 4, 5, 6!
for k in range(2, 7):
    seeds = gen_special_x_prefixes(k)
    analyze_backward_cone("ALL_SPECIAL_X", seeds, k, max_nodes=40000)

# Also check EACH individual Special 4-digit prefix of z (the 8 valid overflow prefixes!)
# Wait: for k=4, what is the mapping from the 8 overflow z-prefixes to y_rows?
# Recall y_i = c_i + c_{i+1} with c_0=0, c_1=1 and p_i(y) = 11 * c_{i+1}:
# z prefix (f0,f1,f2,f3) = (1, 1+c2, c2+c3, c3+c4) -> p(y) = (11, 11*c2, 11*c3, 11*c4)!
print("\n=== PART 2B: Individual 8 Valid Overflow Prefixes (k=4, k=5, k=6) ===", flush=True)
OV4_MAP = {
    "1100": (11, 0, 0, 0),
    "1101": (11, 0, 0, 11),
    "1111": (11, 0, 11, 0),
    "1112": (11, 0, 11, 11),
    "1210": (11, 11, 0, 0),
    "1211": (11, 11, 0, 11),
    "1221": (11, 11, 11, 0),
    "1222": (11, 11, 11, 11),
}
# For each of the 8, filter x in SFT_x(4) that actually projects to that y_row (with g=0)!
sft4 = gen_special_x_prefixes(4)
for name, yrow in OV4_MAP.items():
    x_seeds = [xr for xr in sft4 if any(project_row(xr, u) == yrow for u in (0, 1))]
    print(f"Prefix {name} -> y={yrow}: {len(x_seeds)} SFT_x seeds: {x_seeds}", flush=True)
    analyze_backward_cone(f"OV_{name}", x_seeds, 4, max_nodes=25000)

# --- PART 3: Interior Block Backward Reachability into Special SFT ---
print("\n=== PART 3: Interior Contiguous Block Backward Reachability into Special SFT ===", flush=True)
# Exact interior block transition:
# Given block B of width w, a in {0,1}, b in {0,1}, g in {0,1}:
# if g=0: output width w
# if g=1: output width w-1
def block_next(B, a, b, g):
    w = len(B)
    lo = [a]
    for r in range(w):
        lo.append((B[r] + lo[-1]) // 10)
    hi = [b]
    for r in range(w):
        hi.append((B[w - 1 - r] + hi[-1]) // 10)
    ylo = [(B[r] + lo[r]) % 10 for r in range(w)]
    yhi = [(B[r] + hi[w - 1 - r]) % 10 for r in range(w)]
    if g == 0:
        return tuple(ylo[r] + yhi[r] for r in range(w))
    else:
        return tuple(ylo[r + 1] + yhi[r] for r in range(w - 1))

# Valid interior blocks of width w in Special_y: {0, 11}^w
# Valid interior blocks of width w in SFT_x: generated by any '101'-free binary string of length w+2!
def gen_interior_sft_x(w):
    res = set()
    def dfs(cs):
        if len(cs) == w + 2:
            res.add(tuple(SFT_MAP[(cs[i], cs[i+1], cs[i+2])] for i in range(w)))
            return
        for nxt in (0, 1):
            if len(cs) >= 2 and cs[-2] == 1 and cs[-1] == 0 and nxt == 1:
                continue
            cs.append(nxt)
            dfs(cs)
            cs.pop()
    dfs([])
    return res

for w in (2, 3, 4):
    sft_int = gen_interior_sft_x(w)
    # Also check how many width-w blocks can reach sft_int in 1 step (g=0) or from width w+1 (g=1)
    # Wait: let's iterate backward at fixed width w (allowing g=0 only, AND allowing g=1 by shrinking width from w_max!)
    print(f"Interior SFT_x width w={w}: {len(sft_int)} / {19**w} blocks ({100*len(sft_int)/19**w:.3f}%)", flush=True)

# Starting from Special_y width w=1..5, compute EXACT set of width-(w+d) interior blocks that can reach
# Special_y (width w) in d steps (even allowing arbitrary a, b, g at every step!).
# Specifically: start with target_0 = {0, 11}^w (width w). Wait: at step 1 back (y <- x), we KNOW g=0,
# and x MUST be in interior SFT_x(w)!
# Let's track backward for d steps from SFT_x(w_target) with width growing by +1 whenever g=1 is allowed!
# Wait: even simpler, fix source width W = 4, and for each block B in {0..18}^4, compute the MINIMUM steps
# to reach Special_y (of the surviving width >= 1), OR test reachability of SFT_x!
print("Computing exact reachability from width-3 blocks to SFT_x (allowing both g=0 and g=1)...", flush=True)
# If B has width w, in 1 step:
# g=0 -> width w, g=1 -> width w-1.
# Let's check: for width w=3, what fraction of 19^3 = 6859 blocks can reach SFT_x in 0, 1, 2, 3 steps?
sft1 = gen_interior_sft_x(1)
sft2 = gen_interior_sft_x(2)
sft3 = gen_interior_sft_x(3)
print(f"  SFT1={sorted(sft1)} ({len(sft1)}/19), SFT2={len(sft2)}/361, SFT3={len(sft3)}/6859", flush=True)

# Depth-d backward reachability into SFT (where a block of width 3 can take g=0 staying width 3,
# or g=1 dropping to width 2, or another g=1 dropping to width 1).
# Compute reach[d][w] = set of width-w blocks that can hit SFT_x(w') (for some w' >= 1) in <= d steps
# Wait: if w' drops to 1, SFT1 has size 5 ({0,5,9,10,15}), very permissive. What if we require w' >= 2?
# Let's check reach_exact(d, w) = width-w blocks reaching SFT_x of width w_end >= 2 in EXACTLY d steps!
reach_w2 = {2: set(sft2), 3: set(sft3)}
# Compute 1-step predecessors of reach_w2[2] among width 2 (g=0) and width 3 (g=1),
# and 1-step predecessors of reach_w2[3] among width 3 (g=0).
from itertools import product
all_w2 = list(product(range(19), repeat=2))
all_w3 = list(product(range(19), repeat=3))
cur2 = set(sft2)
cur3 = set(sft3)
for step in range(1, 7):
    nxt2 = set()
    for B in all_w2:
        if any(block_next(B, a, b, 0) in cur2 for a in (0, 1) for b in (0, 1)):
            nxt2.add(B)
    nxt3 = set()
    for B in all_w3:
        ok = False
        for a in (0, 1):
            for b in (0, 1):
                if block_next(B, a, b, 0) in cur3 or block_next(B, a, b, 1) in cur2:
                    ok = True
                    break
            if ok:
                break
        if ok:
            nxt3.add(B)
    print(f"  Step -{step} before SFT_x (end width >= 2): w=2 has {len(nxt2)}/361, w=3 has {len(nxt3)}/6859", flush=True)
    cur2, cur3 = nxt2, nxt3

# --- PART 4: Check the 196 orbit against the Special k-column backward cones! ---
print("\n=== PART 4: Check 196 orbit (t=0..500) vs SFT_x and Special_y prefixes ===", flush=True)
x = 196
hits_sft = {k: [] for k in (2, 3, 4, 5)}
sft_sets = {k: set(gen_special_x_prefixes(k)) for k in (2, 3, 4, 5)}
for t in range(501):
    ps = pair_sums(x)
    for k in (2, 3, 4, 5):
        if len(ps) >= k and tuple(ps[:k]) in sft_sets[k]:
            hits_sft[k].append((t, tuple(ps[:k])))
    x = T(x)
for k in (2, 3, 4, 5):
    print(f"196 hits SFT_x(k={k}) in t=0..500: {len(hits_sft[k])} times, first 5={hits_sft[k][:5]}", flush=True)
