"""
Ruthless Test of the Case II (Special / Overflow Palindrome) Bounded-Depth Conjecture!

We found that across ALL Special palindromes of output length L_z = 4..19 (L_y = 3..18),
the MAXIMUM exact first-hit depth is ONLY 9!
And both infinite rays (11110..01111 and 1210..0121) plateaued at depth 9 and depth 8 up to L_y = 20,
killed universally by dead prefixes (1, 0, d<=8) and (1, 5, 17)!

Now we try HARD to BREAK the depth-9 ceiling:
Part 1: Exhaustive exact full-length first-hit census for L_y = 19, 20, 21, 22 (2,304 Special targets -> L_z up to 23!).
Part 2: Inspect ALL depth-9 targets at L_y = 17, and ALL depth >= 10 targets (if ANY exist!).
Part 3: Deep targeted search on L_y = 21..34 for `11110..01111`, `1210..0121`, periodic Special patterns,
        and 300 random Special y's of lengths 25..36 (using randomized DFS to hunt for depth >= 10!).
Part 4: Check the EXACT depth-8 / depth-9 frontier of 1210..0121 (L_y=20) and 11110..01111 (L_y=19):
        what outer 3-column / 4-column prefixes kill EVERY single branch?
Part 5: Inspect the exact pair-sum collapse of 1186060307891929990 at t=257..260 (16 WW -> 0 in 1 step!).
"""
import random
import time

t0 = time.time()
def log(msg):
    print(f"[{time.time()-t0:6.2f}s] {msg}", flush=True)

def is_pal_ps(p):
    return all(x < 10 for x in p) or all(x in (0, 11) for x in p)

def full_exact_preds(target_full, limit=None):
    Lt = len(target_full)
    results = []
    # g = 0
    L = Lt
    m = L // 2
    odd = (L % 2 == 1)
    def dfs0(i, c_in, b_out, acc):
        if limit and len(results) >= limit:
            return
        if i == m:
            if not odd:
                if c_in == b_out:
                    half = tuple(acc)
                    results.append(half + half[::-1])
            else:
                t = target_full[m]
                if t & 1:
                    return
                y_mid = t >> 1
                if y_mid >= 10:
                    return
                p = y_mid + 10 * b_out - c_in
                p_min = 2 if m == 0 else 0
                if p_min <= p <= 18 and (p & 1) == 0 and (p + c_in) // 10 == b_out and (p + c_in) % 10 == y_mid:
                    half = tuple(acc) + (p,)
                    results.append(half + half[:-1][::-1])
            return
        t = target_full[i]
        p_min = 1 if i == 0 else 0
        for c_next in (0, 1):
            for b_in in (0, 1):
                num = t + 10 * (b_out + c_next) - c_in - b_in
                if num < 0 or (num & 1):
                    continue
                p = num >> 1
                if p < p_min or p > 18:
                    continue
                if (p + c_in) // 10 != c_next or (p + b_in) // 10 != b_out:
                    continue
                if (p + c_in) % 10 + (p + b_in) % 10 != t:
                    continue
                acc.append(p)
                dfs0(i + 1, c_next, b_in, acc)
                acc.pop()
    dfs0(0, 0, 0, [])

    # g = 1
    if Lt >= 2:
        L1 = Lt - 1
        m1 = L1 // 2
        odd1 = (L1 % 2 == 1)
        def dfs1(i, c_in, b_out, s_in, acc):
            if limit and len(results) >= limit:
                return
            if i == m1:
                if not odd1:
                    if c_in == b_out and 2 * s_in == target_full[m1]:
                        half = tuple(acc)
                        results.append(half + half[::-1])
                else:
                    t = target_full[m1]
                    y_mid = t - s_in
                    if 0 <= y_mid <= 9:
                        p = y_mid + 10 * b_out - c_in
                        p_min = 2 if m1 == 0 else 0
                        if p_min <= p <= 18 and (p & 1) == 0 and (p + c_in) // 10 == b_out and (p + c_in) % 10 == y_mid:
                            half = tuple(acc) + (p,)
                            results.append(half + half[:-1][::-1])
                return
            t = target_full[i]
            y_lo = t - s_in
            if y_lo < 0 or y_lo > 9:
                return
            p_min = 1 if i == 0 else 0
            for c_next in (0, 1):
                p = y_lo + 10 * c_next - c_in
                if p < p_min or p > 18 or (p + c_in) // 10 != c_next:
                    continue
                for b_in in (0, 1):
                    if (p + b_in) // 10 != b_out:
                        continue
                    y_hi = (p + b_in) % 10
                    acc.append(p)
                    dfs1(i + 1, c_next, b_in, y_hi, acc)
                    acc.pop()
        dfs1(0, 0, 1, 1, [])
    return sorted(set(results))

def y_to_z_str(y_ps):
    c = 0
    z_digs = []
    for p in y_ps:
        s = p + c
        z_digs.append(s % 10)
        c = s // 10
    z_digs.append(c)
    return "".join(map(str, z_digs[::-1]))

def gen_all_special_y(Ly):
    m = Ly // 2
    odd = (Ly % 2 == 1)
    res = []
    def dfs(acc):
        if len(acc) == m:
            if odd:
                half = tuple(acc) + (0,)
                res.append(half + half[:-1][::-1])
            else:
                half = tuple(acc)
                res.append(half + half[::-1])
            return
        for v in (0, 11):
            acc.append(v); dfs(acc); acc.pop()
    dfs([11])
    return res

def exact_first_hit_bfs(y_ps, cap=8000):
    best = (1, y_ps, [y_ps])
    parent = {y_ps: None}
    q = [(y_ps, 1)]
    idx = 0
    capped = False
    while idx < len(q):
        v, d = q[idx]; idx += 1
        for u in full_exact_preds(v, limit=2000):
            if is_pal_ps(u):
                continue
            if u not in parent:
                parent[u] = v
                nd = d + 1
                if nd > best[0]:
                    path = [u]
                    cur = v
                    while cur is not None:
                        path.append(cur); cur = parent[cur]
                    best = (nd, u, path)
                q.append((u, nd))
                if len(parent) >= cap:
                    capped = True
                    break
        if capped:
            break
    return best, len(parent), capped, parent

# ==============================================================================
# PART 1: Exhaustive Census L_y = 17 (to list the 5 depth-9s), plus L_y = 19, 20, 21, 22!
# ==============================================================================
log("=== PART 1: Exhaustive Exact Full-Length Special First-Hit Census (L_y = 17, 19..22) ===")
for Ly in [17, 19, 20, 21, 22]:
    ys = gen_all_special_y(Ly)
    max_f = (0, None, None)
    tot_nodes = 0
    capped_cnt = 0
    depth_dist = {}
    ge9 = []
    for y_ps in ys:
        bf, nf, cap, _ = exact_first_hit_bfs(y_ps, cap=6000)
        tot_nodes += nf
        if cap:
            capped_cnt += 1
        depth_dist[bf[0]] = depth_dist.get(bf[0], 0) + 1
        if bf[0] > max_f[0]:
            max_f = bf
        if bf[0] >= 9:
            ge9.append((bf[0], y_to_z_str(y_ps), bf[1], bf[2], cap))
    z_best = y_to_z_str(max_f[2][-1])
    log(f"L_y={Ly:2d} (L_z={Ly+1:2d}, {len(ys):4d} Special y's): MAX FIRST-HIT = {max_f[0]:2d} (z={z_best}) | capped={capped_cnt} | tot_nodes={tot_nodes} | dist={sorted(depth_dist.items())}")
    if Ly == 17:
        for d, zs, u0, _, cap in ge9:
            log(f"   L_y=17 depth={d}: z={zs}, u0[:6]={u0[:6]}, cap={cap}")
    for d, zs, u0, path, cap in ge9:
        if d >= 10:
            log(f"   *** DEPTH >= 10 BROKEN!! d={d}, z={zs} ***")
            for si, row in enumerate(path):
                log(f"      step {si:2d} (L={len(row):2d}): {row}")
            break  # print first depth >= 10 per Ly

# ==============================================================================
# PART 2: Inspect the EXACT leaf prefixes killing 1210..0121 (L_y=20) & 11110..01111 (L_y=19)
# ==============================================================================
log("\n=== PART 2: Exact Leaf Prefix Anatomy of 1210..0121 (L_y=20) & 11110..01111 (L_y=19) ===")
for name, y_ps in [
    ("1210..0121 (L_y=20)", tuple([11, 11] + [0]*16 + [11, 11])),
    ("11110..01111 (L_y=19)", tuple([11, 0, 11] + [0]*13 + [11, 0, 11])),
    ("11110..01111 (L_y=23)", tuple([11, 0, 11] + [0]*17 + [11, 0, 11])),
    ("1210..0121 (L_y=24)", tuple([11, 11] + [0]*20 + [11, 11])),
]:
    bf, nf, cap, parent = exact_first_hit_bfs(y_ps, cap=12000)
    # Compute depths and find all leaves (nodes with no non-pal pred)
    depths = {y_ps: 1}
    # Recompute depths via recursion on parent
    def get_d(u):
        if u in depths: return depths[u]
        d = get_d(parent[u]) + 1
        depths[u] = d
        return d
    for u in list(parent.keys()):
        get_d(u)
    maxd = max(depths.values())
    top_nodes = [u for u, d in depths.items() if d == maxd]
    pref4 = sorted(set(u[:4] for u in top_nodes))
    pref3 = sorted(set(u[:3] for u in top_nodes))
    log(f"{name}: max_d={maxd}, nodes={nf}, capped={cap}, #nodes_at_maxd={len(top_nodes)}")
    log(f"   distinct pref3 at max_d: {pref3}")
    log(f"   distinct pref4 at max_d (first 12): {pref4[:12]}")

# ==============================================================================
# PART 3: Randomized Deep-DFS Hunt for Depth >= 10 across L_y = 23..36!
# ==============================================================================
log("\n=== PART 3: Randomized Deep-DFS Hunt for Depth >= 10 across L_y = 23..36 ===")
rng = random.Random(42)
best_hunt = (0, None, None)

def dfs_deep_hunt(y_ps, max_visits=2500):
    """DFS prioritizing deepest nodes and non-dead outer prefixes to hunt for depth >= 10."""
    best = (1, [y_ps])
    visited = {y_ps}
    # stack of (node, path)
    stack = [(y_ps, [y_ps])]
    visits = 0
    while stack and visits < max_visits:
        v, path = stack.pop()
        visits += 1
        preds = full_exact_preds(v, limit=100)
        # Filter non-pal
        valid = [u for u in preds if not is_pal_ps(u) and u not in visited]
        if not valid:
            continue
        # Prioritize ones with larger p_0 or not starting with (1,0,...) or (1,5,17)
        rng.shuffle(valid)
        for u in valid[:8]:  # sample up to 8 branches per node to go deep fast!
            visited.add(u)
            npath = [u] + path
            if len(npath) > best[0]:
                best = (len(npath), npath)
            stack.append((u, npath))
    return best

# Test structured and random Special y's of lengths 23..36
test_targets = []
for Ly in range(23, 35):
    # Pure 11110..01111
    test_targets.append((f"1111_L{Ly}", tuple([11, 0, 11] + [0]*(Ly-6) + [11, 0, 11])))
    # Pure 1210..0121
    test_targets.append((f"1210_L{Ly}", tuple([11, 11] + [0]*(Ly-4) + [11, 11])))
    # 15 random Special y's
    m = Ly // 2
    odd = (Ly % 2 == 1)
    for r_i in range(15):
        half = [11] + [rng.choice((0, 11)) for _ in range(m - 1)]
        if odd:
            full = tuple(half + [0] + half[::-1])
        else:
            full = tuple(half + half[::-1])
        test_targets.append((f"rand_L{Ly}_{r_i}", full))

for label, y_ps in test_targets:
    d, path = dfs_deep_hunt(y_ps, max_visits=2000)
    if d > best_hunt[0]:
        best_hunt = (d, label, path)
        log(f"  [HUNT NEW BEST] {label}: depth={d}, z={y_to_z_str(y_ps)}")
        if d >= 10:
            for si, row in enumerate(path):
                log(f"     step {si:2d} (L={len(row):2d}): {row[:8]}...{row[-4:]}")

log(f"Hunt complete over {len(test_targets)} targets (L_y=23..34): best depth found = {best_hunt[0]} ({best_hunt[1]})")

# ==============================================================================
# PART 4: Inspect exact collapse of 1186060307891929990 at t=257..260!
# ==============================================================================
log("\n=== PART 4: Exact Pair-Sum Collapse of 1186060307891929990 (t=257..260) ===")
def T_int(n): return n + int(str(n)[::-1])
def ps_int(n):
    ds = [int(c) for c in str(n)[::-1]]
    L = len(ds)
    return [ds[i] + ds[L - 1 - i] for i in range(L)]

x = 1186060307891929990
for t in range(261):
    if t >= 257:
        ps = ps_int(x)
        # Print first half (since symmetric!) and digit distribution of ps
        half = ps[:(len(ps)+1)//2]
        hist = {v: ps.count(v) for v in sorted(set(ps))}
        log(f"  t={t} (L={len(ps)}): ps_hist={hist}")
        log(f"    half={half}")
    x = T_int(x)

log("DONE!")
