"""
Comprehensive Exploratory Run:
1. Exact full-length Special palindrome backward census for ALL Special y of lengths L_y = 13..18
   (672 total Special targets -> L_z up to 19 digits!) to find the TRUE max first-hit depth!
2. Inspect full deepest paths for 1210..0121 (L_y=14,18,20) and 11110..01111 (L_y=15,19).
3. Inspect the k-column backward graph of `x=(5,10,5,0,0,0,0,0)` (11110000) and
   `x=(5,15,9,9,9,9,9,9)` (12100000): why did they hit 4000 nodes? Exact cycles + 1-col lifting test!
4. Slow-motion collapse anatomy of the hardest known delayed palindromes (d=24, 55, 261, 293)
   vs 196 (t=0..500): how does a 132-digit number suddenly collapse to Free (all p_i < 10)?
5. Check the 10 remaining `leadone` prefixes in the Free branch at k=6 (quick check).
"""
from functools import lru_cache
import time

t0 = time.time()
def log(msg):
    print(f"[{time.time()-t0:6.2f}s] {msg}", flush=True)

def T_int(n):
    return n + int(str(n)[::-1])

def is_pal_int(n):
    s = str(n)
    return s == s[::-1]

def pair_sums_int(n):
    ds = [int(c) for c in str(n)[::-1]]
    L = len(ds)
    return [ds[i] + ds[L - 1 - i] for i in range(L)]

def is_pal_ps(p):
    return all(x < 10 for x in p) or all(x in (0, 11) for x in p)

def full_exact_preds(target_full):
    Lt = len(target_full)
    results = []
    # g = 0
    L = Lt
    m = L // 2
    odd = (L % 2 == 1)
    def dfs0(i, c_in, b_out, acc):
        if i == m:
            if not odd:
                if c_in == b_out:
                    half = tuple(acc)
                    results.append(half + half[::-1])
            else:
                t = target_full[m]
                if t % 2 != 0:
                    return
                y_mid = t // 2
                if y_mid >= 10:
                    return
                p = y_mid + 10 * b_out - c_in
                p_min = 2 if m == 0 else 0
                if p_min <= p <= 18 and p % 2 == 0 and (p + c_in) // 10 == b_out and (p + c_in) % 10 == y_mid:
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
                        if p_min <= p <= 18 and p % 2 == 0 and (p + c_in) // 10 == b_out and (p + c_in) % 10 == y_mid:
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

def exact_first_hit_bfs(y_ps, cap=15000):
    best = (1, y_ps, [y_ps])
    parent = {y_ps: None}
    q = [(y_ps, 1)]
    idx = 0
    capped = False
    while idx < len(q):
        v, d = q[idx]; idx += 1
        for u in full_exact_preds(v):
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
    return best, len(parent), capped

# ==============================================================================
# PART 1: Exhaustive Special First-Hit Census for L_y = 13..18
# ==============================================================================
log("=== PART 1: Exhaustive Exact Full-Length Special First-Hit Census (L_y = 13..18) ===")
overall_record = (0, None, None)
for Ly in range(13, 19):
    ys = gen_all_special_y(Ly)
    max_f = (0, None, None)
    tot_nodes = 0
    capped_cnt = 0
    depth_dist = {}
    for y_ps in ys:
        bf, nf, cap = exact_first_hit_bfs(y_ps, cap=10000)
        tot_nodes += nf
        if cap:
            capped_cnt += 1
        depth_dist[bf[0]] = depth_dist.get(bf[0], 0) + 1
        if bf[0] > max_f[0]:
            max_f = bf
    z_best = y_to_z_str(max_f[2][-1])
    log(f"L_y={Ly:2d} (L_z={Ly+1:2d}, {len(ys):3d} Special y's): MAX FIRST-HIT = {max_f[0]:2d} (z={z_best}) | capped={capped_cnt} | tot_nodes={tot_nodes} | dist={sorted(depth_dist.items())}")
    if max_f[0] > overall_record[0]:
        overall_record = max_f
        log(f"  *** NEW RECORD FIRST-HIT SPECIAL DEPTH = {max_f[0]} -> z={z_best} ***")
        for si, row in enumerate(max_f[2]):
            log(f"    step {si:2d} (L={len(row):2d}): {row}")

# ==============================================================================
# PART 2: Inspect deepest paths of 1210..0121 (L_y=14, 18) and 11110..01111 (L_y=15, 19)
# ==============================================================================
log("\n=== PART 2: Deepest Paths of 1210..0121 (L_y=14, 18) and 11110..01111 (L_y=15) ===")
for name, y_ps in [
    ("1210..0121 (L_y=14)", tuple([11, 11] + [0]*10 + [11, 11])),
    ("1210..0121 (L_y=18)", tuple([11, 11] + [0]*14 + [11, 11])),
    ("11110..01111 (L_y=15)", tuple([11, 0, 11] + [0]*9 + [11, 0, 11])),
]:
    bf, nf, cap = exact_first_hit_bfs(y_ps, cap=15000)
    log(f"{name}: depth={bf[0]}, nodes={nf}, capped={cap}")
    for si, row in enumerate(bf[2]):
        log(f"  step {si:2d} (L={len(row):2d}): {row}")

# ==============================================================================
# PART 3: Why did 11110000 and 12100000 stay open in k-column projection?
# ==============================================================================
log("\n=== PART 3: Cycle & Lifting Analysis on k-column cones of 11110000 and 12100000 ===")
@lru_cache(maxsize=None)
def backward_k_preds(target: tuple) -> tuple:
    k = len(target)
    res = set()
    def dfs0(i, c_in, b_out, acc):
        if i == k:
            res.add(tuple(acc)); return
        t = target[i]; p_min = 1 if i == 0 else 0
        for c_next in (0, 1):
            for b_in in (0, 1):
                num = t + 10 * (b_out + c_next) - c_in - b_in
                if num < 0 or (num & 1): continue
                p = num >> 1
                if p < p_min or p > 18: continue
                if (p + c_in) // 10 != c_next or (p + b_in) // 10 != b_out: continue
                if (p + c_in) % 10 + (p + b_in) % 10 != t: continue
                acc.append(p); dfs0(i + 1, c_next, b_in, acc); acc.pop()
    dfs0(0, 0, 0, [])
    def dfs1(i, c_in, b_out, s_in, acc):
        if i == k:
            res.add(tuple(acc)); return
        t = target[i]; y_lo = t - s_in
        if y_lo < 0 or y_lo > 9: return
        p_min = 1 if i == 0 else 0
        for c_next in (0, 1):
            p = y_lo + 10 * c_next - c_in
            if p < p_min or p > 18 or (p + c_in) // 10 != c_next: continue
            for b_in in (0, 1):
                if (p + b_in) // 10 != b_out: continue
                acc.append(p); dfs1(i + 1, c_next, b_in, (p + b_in) % 10, acc); acc.pop()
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
        yhi = (w[i] + hi[k - 1 - i]) % 10 if g == 0 else (1 if i == 0 else (w[i - 1] + hi[k - i]) % 10)
        out.append(ylo + yhi)
    return tuple(out)

def find_cycle_and_test_lift(seed, name, max_nodes=25000):
    visited = {seed}
    parent = {seed: None}
    q = [seed]
    idx = 0
    found_cyc = None
    while idx < len(q) and len(visited) < max_nodes:
        u = q[idx]; idx += 1
        for p in backward_k_preds(u):
            if p in visited:
                # Check if u is reachable backwards from p (i.e. p is an ancestor of u in BFS tree)
                # Walk up parent pointers from u to see if p is on path to seed
                cur = u
                cyc = [u]
                hit = False
                while cur is not None:
                    if cur == p:
                        hit = True
                        break
                    cur = parent[cur]
                    if cur is not None:
                        cyc.append(cur)
                if hit:
                    found_cyc = cyc  # forward order: p = cyc[-1] -> ... -> u = cyc[0] -> p? Wait: parent[a]=b means a -> b (forward)!
                    # Wait: we did backward BFS: p in preds(u), so p -> u forward!
                    # parent[child] = parent_node means child -> parent_node forward!
                    # Walking parent from u goes forward: u -> parent[u] -> ... -> p!
                    # And p -> u forward closes the cycle!
                    break
            else:
                visited.add(p)
                parent[p] = u
                q.append(p)
        if found_cyc:
            break
    if not found_cyc:
        if idx == len(q):
            log(f"  [{name}] COMPLETE ACYCLIC! nodes={len(visited)}")
        else:
            log(f"  [{name}] CAPPED at {len(visited)} nodes, no tree-back-edge cycle found")
        return
    # Verify forward cycle: cyc[0] -> cyc[1] -> ... -> cyc[-1] -> cyc[0]
    m = len(found_cyc)
    ok_cyc = all(any(project_row(found_cyc[i], u) == found_cyc[(i+1)%m] for u in (0,1)) for i in range(m))
    # Test 1-column lifting of 2 full periods of found_cyc!
    k = len(seed)
    seq = [found_cyc[i % m] for i in range(2 * m + 1)]
    states = set((seq[0] + (d,)) for d in range(19))
    surv = [len(states)]
    for step_i in range(len(seq) - 1):
        nxt_states = set()
        tgt = seq[step_i + 1]
        for w_ext in states:
            for u in (0, 1):
                img = project_row(w_ext, u)
                if img[:k] == tgt:
                    nxt_states.add(img)
        states = nxt_states
        surv.append(len(states))
        if not states:
            break
    log(f"  [{name}] CYCLE FOUND! period={m}, valid={ok_cyc}, 1-col lift surv={surv} (dead at edge {len(surv)-1 if not states else 'SURVIVES'})")
    log(f"     sample rows: {found_cyc[:5]}")

for name, seed in [
    ("1111 (k=4)", (5, 10, 5, 0)),
    ("11110 (k=5)", (5, 10, 5, 0, 0)),
    ("111100 (k=6)", (5, 10, 5, 0, 0, 0)),
    ("1111000 (k=7)", (5, 10, 5, 0, 0, 0, 0)),
    ("1210 (k=4)", (5, 15, 9, 9)),
    ("12100 (k=5)", (5, 15, 9, 9, 9)),
    ("121000 (k=6)", (5, 15, 9, 9, 9, 9)),
    ("1210000 (k=7)", (5, 15, 9, 9, 9, 9, 9)),
]:
    find_cycle_and_test_lift(seed, name, max_nodes=25000)

# ==============================================================================
# PART 4: Slow-Motion Collapse Anatomy of Hardest Delayed Palindromes vs 196!
# ==============================================================================
log("\n=== PART 4: Slow-Motion Collapse Anatomy of Delayed Palindromes vs 196 ===")
STRONG_W = {6, 7, 8, 16, 17, 18}

def stats_of(n):
    ps = pair_sums_int(n)
    L = len(ps)
    c = [0] * (L + 1)
    for i in range(L):
        c[i + 1] = (ps[i] + c[i]) // 10
    ge10 = sum(1 for p in ps if p >= 10)
    non011 = sum(1 for p in ps if p not in (0, 11))
    ww = sum(1 for i in range(L - 1) if ps[i] in STRONG_W and ps[i+1] in STRONG_W)
    nines = sum(1 for p in ps if p == 9)
    max_nine_run = 0
    cur_run = 0
    for p in ps:
        if p == 9:
            cur_run += 1
            if cur_run > max_nine_run: max_nine_run = cur_run
        else:
            cur_run = 0
    asym_pal = sum(1 for i in range(L) if c[i] != c[L - 1 - i])
    return dict(L=L, g=c[L], ge10=ge10, non011=non011, ww=ww, nines=nines, max9=max_nine_run, asym=asym_pal)

for label, seed, hit_d in [
    ("89 (d=24)", 89, 24),
    ("10911 (d=55)", 10911, 55),
    ("1186060307891929990 (d=261)", 1186060307891929990, 261),
    ("1000206827388999999095750 (d=293)", 1000206827388999999095750, 293),
]:
    log(f"\n--- {label} (last 10 steps before palindrome) ---")
    x = seed
    hist = []
    for t in range(hit_d):
        if t >= hit_d - 10:
            st = stats_of(x)
            hist.append((t, st))
        x = T_int(x)
    for t, st in hist:
        log(f"  t={t:3d} (d-{hit_d-t:2d}): L={st['L']:3d} g={st['g']} ge10={st['ge10']:3d} non011={st['non011']:3d} WW={st['ww']:2d} nines={st['nines']:2d} max9={st['max9']:2d} asym={st['asym']:3d}")

log("\n--- 196 baseline statistics across t=100..500 ---")
x = 196
min_ge10 = (999, -1, 0)
min_non011 = (999, -1, 0)
min_ww = (999, -1, 0)
max_nine_196 = (0, -1, 0)
for t in range(501):
    if t >= 100:
        st = stats_of(x)
        if st["ge10"] < min_ge10[0]: min_ge10 = (st["ge10"], t, st["L"])
        if st["non011"] < min_non011[0]: min_non011 = (st["non011"], t, st["L"])
        if st["ww"] < min_ww[0]: min_ww = (st["ww"], t, st["L"])
        if st["max9"] > max_nine_196[0]: max_nine_196 = (st["max9"], t, st["L"])
    x = T_int(x)
log(f"196 (t=100..500): min_ge10={min_ge10}, min_non011={min_non011}, min_WW={min_ww}, max_9run={max_nine_196}")
log("DONE!")
