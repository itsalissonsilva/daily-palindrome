"""
Comprehensive Exploratory Run (Frontiers 1, 2, 3, 4):
Part 1: Exact Center-Mirror Projection Automaton (k=2 complete: 551 states; k=3 complete: 10,469 states!)
        - Self-test on 5,000 real integers (k=2, k=3)
        - Complete finite-rank (universally excluded) classification for Free & Special centers
        - Exact Tarjan SCC analysis (is there ANY closed safe sink SCC?)
        - Check 196's center trajectory (t=0..500)
Part 2: Guided backward construction of depth >= 17 Case II (Special) first-hit palindromes
        on `1210^a 121121 0^a 121` (testing if depth grows unboundedly as a grows!)
Part 3: Deep statistical & structural comparison of 196 (t=100..1500) vs uniform random digits +
        exact census of 3-step unconditional interior witnesses at width w=3 (out of 6,859 blocks).
Part 4: Quick reconnaissance of Base-10 vs Base-9/Base-11/Base-13 periodic carry lattices
        (why do bases 2, 9, 11, 13 admit self-reproducing Lychrel templates while base 10 resists?).
"""
from itertools import product
import math
import time

START_TIME = time.time()
def log(msg):
    print(f"[{time.time()-START_TIME:6.2f}s] {msg}", flush=True)

def T_int(n): return n + int(str(n)[::-1])
def is_pal_int(n): s = str(n); return s == s[::-1]
def ps_int(n):
    ds = [int(c) for c in str(n)[::-1]]
    L = len(ds)
    return tuple(ds[i] + ds[L - 1 - i] for i in range(L))

def is_pal_ps(p):
    return all(x < 10 for x in p) or all(x in (0, 11) for x in p)

def ps_to_concrete_int(p):
    L = len(p); ds = [0] * L; m = L // 2
    for i in range(m):
        s = p[i]
        d_hi = min(9, s)
        ds[i] = s - d_hi
        ds[L - 1 - i] = d_hi
    if L % 2 == 1:
        ds[m] = p[m] // 2
    return int("".join(str(d) for d in ds[::-1]))

# ==============================================================================
# PART 1: COMPLETE CENTER-MIRROR PROJECTION AUTOMATON (k=2 and k=3)
# ==============================================================================
log("=== PART 1: Complete Center-Mirror Projection Automaton (k=2, k=3) ===")

def center_view(ps, k):
    L = len(ps)
    m = L // 2
    if L % 2 == 0:
        return (0, tuple(ps[m - 1 - r] for r in range(k)))
    else:
        return (1, tuple(ps[m - r] for r in range(k)))

def center_step_image(state, a, g, extra_p=None):
    par, tup = state
    k = len(tup)
    if par == 0:
        w = list(tup[::-1]) + list(tup)  # len 2k
        c = a; y = []
        for p in w:
            s = p + c; y.append(s % 10); c = s // 10
        if g == 0:
            return (0, tuple(y[k - 1 - r] + y[k + r] for r in range(k)))
        else:
            return (1, (2 * y[k],) + tuple(y[k - r] + y[k + r] for r in range(1, k)))
    else:
        if g == 0:
            w = list(tup[:0:-1]) + list(tup)  # len 2k-1
            c = a; y = []
            for p in w:
                s = p + c; y.append(s % 10); c = s // 10
            return (1, (2 * y[k - 1],) + tuple(y[k - 1 - r] + y[k - 1 + r] for r in range(1, k)))
        else:
            w = [extra_p] + list(tup[:0:-1]) + list(tup) + [extra_p]  # len 2k+1
            c = a; y = []
            for p in w:
                s = p + c; y.append(s % 10); c = s // 10
            return (0, tuple(y[k - r] + y[k + 1 + r] for r in range(k)))

# Self-test on 5,000 real integers of length >= 2k+1!
for k in (2, 3):
    misses = 0; tested = 0
    base = 10**(2*k)  # length 2k+1
    for offset in range(2500):
        for n in (base + offset * 37, base * 10 + offset * 37):  # both odd (2k+1) and even (2k+2)!
            ps = ps_int(n)
            tested += 1
            st = center_view(ps, k)
            nxt_ps = ps_int(T_int(n))
            tgt = center_view(nxt_ps, k)
            g = 1 if len(nxt_ps) > len(ps) else 0
            imgs = set()
            if st[0] == 0 or g == 0:
                for a in (0, 1):
                    imgs.add(center_step_image(st, a, g))
            else:
                for a in (0, 1):
                    for ep in range(19):
                        imgs.add(center_step_image(st, a, g, ep))
            if tgt not in imgs:
                misses += 1
                log(f"  CENTER MISS n={n} st={st} tgt={tgt} g={g}")
                break
        if misses: break
    log(f"Center-mirror self-test k={k}: tested={tested}, misses={misses}")

def tarjan_scc(nodes, adj):
    idx_cnt = 0; idx_map = {}; low_map = {}; on_stk = set(); stk = []; out_sccs = []
    for start in nodes:
        if start in idx_map: continue
        call_stk = [(start, iter(adj[start]))]
        idx_map[start] = low_map[start] = idx_cnt; idx_cnt += 1
        stk.append(start); on_stk.add(start)
        while call_stk:
            v, it = call_stk[-1]
            try:
                w = next(it)
                if w not in idx_map:
                    idx_map[w] = low_map[w] = idx_cnt; idx_cnt += 1
                    stk.append(w); on_stk.add(w)
                    call_stk.append((w, iter(adj[w])))
                elif w in on_stk:
                    if idx_map[w] < low_map[v]: low_map[v] = idx_map[w]
            except StopIteration:
                call_stk.pop()
                if call_stk:
                    pv = call_stk[-1][0]
                    if low_map[v] < low_map[pv]: low_map[pv] = low_map[v]
                if low_map[v] == idx_map[v]:
                    comp = []
                    while True:
                        w = stk.pop(); on_stk.remove(w); comp.append(w)
                        if w == v: break
                    out_sccs.append(comp)
    return out_sccs

for k in (2, 3):
    all_even = [(0, tup) for tup in product(range(19), repeat=k)]
    all_odd = [(1, (p0,) + rest) for p0 in range(0, 19, 2) for rest in product(range(19), repeat=k-1)]
    all_st = all_even + all_odd
    fwd = {s: set() for s in all_st}
    bwd = {s: set() for s in all_st}
    for s in all_st:
        if s[0] == 0:
            for a in (0, 1):
                for g in (0, 1):
                    img = center_step_image(s, a, g)
                    fwd[s].add(img); bwd[img].add(s)
        else:
            for a in (0, 1):
                img0 = center_step_image(s, a, 0)
                fwd[s].add(img0); bwd[img0].add(s)
                for ep in range(19):
                    img1 = center_step_image(s, a, 1, ep)
                    fwd[s].add(img1); bwd[img1].add(s)
    rem = {s: len(bwd[s]) for s in all_st}
    rank = {}
    q = [s for s in all_st if rem[s] == 0]
    for s in q: rank[s] = 0
    idx = 0
    while idx < len(q):
        u = q[idx]; idx += 1
        for v in fwd[u]:
            rem[v] -= 1
            if rem[v] == 0:
                rank[v] = max((rank[p] for p in bwd[v]), default=-1) + 1
                q.append(v)
    no_pred = [s for s in all_st if len(bwd[s]) == 0]
    free_tot = sum(1 for s in all_st if all(x < 10 for x in s[1]))
    free_rk = [s for s in rank if all(x < 10 for x in s[1])]
    spec_tot = sum(1 for s in all_st if all(x in (0, 11) for x in s[1]))
    spec_rk = [s for s in rank if all(x in (0, 11) for x in s[1])]
    log(f"Center k={k}: states={len(all_st)}, zero_pred={len(no_pred)}, FINITE_RANK={len(rank)} (max_rank={max(rank.values()) if rank else -1})")
    log(f"  FREE ranked:    {len(free_rk)} / {free_tot} ({100*len(free_rk)/free_tot:.1f}%)")
    log(f"  SPECIAL ranked: {len(spec_rk)} / {spec_tot} ({100*len(spec_rk)/spec_tot:.1f}%)")
    if spec_rk:
        log(f"  Ranked SPECIAL k={k} centers: {[(s, rank[s]) for s in spec_rk[:12]]}")
    if k == 2 and free_rk:
        log(f"  Ranked FREE k=2 centers: {[(s, rank[s]) for s in free_rk[:15]]}")
    sccs = tarjan_scc(all_st, fwd)
    nt = sorted([c for c in sccs if len(c) > 1 or c[0] in fwd[c[0]]], key=len, reverse=True)
    log(f"  SCCs: total={len(sccs)}, nontrivial={len(nt)}, top sizes={[len(c) for c in nt[:8]]}")
    for ci, comp in enumerate(nt[:5]):
        cset = set(comp)
        is_sink = all(fwd[u].issubset(cset) for u in comp)
        has_free = any(all(x < 10 for x in u[1]) for u in comp)
        has_spec = any(all(x in (0, 11) for x in u[1]) for u in comp)
        log(f"    SCC#{ci}: size={len(comp)}, sink={is_sink}, has_free={has_free}, has_spec={has_spec}")
    # Also check: what is the MAXIMUM rank of any FREE center at k=3, and print sample zero-pred even/odd centers!
    if k == 3:
        even_free_rk = [s for s in free_rk if s[0] == 0]
        odd_free_rk = [s for s in free_rk if s[0] == 1]
        log(f"  k=3 FREE ranked breakdown: even={len(even_free_rk)}/1000, odd={len(odd_free_rk)}/500")
        log(f"  Sample k=3 ranked FREE even: {[(s[1], rank[s]) for s in even_free_rk[:10]]}")
        log(f"  Sample k=3 ranked FREE odd:  {[(s[1], rank[s]) for s in odd_free_rk[:10]]}")

# ==============================================================================
# PART 2: Guided Backward Construction of Depth >= 17 Case II (Special) Palindromes!
# ==============================================================================
log("\n=== PART 2: Prefix-Guided Hunt for Depth 17+ Case II (Special) Palindromes ===")
def full_exact_preds(target_full, limit=None):
    Lt = len(target_full); results = []
    L = Lt; m = L // 2; odd = (L % 2 == 1)
    def dfs0(i, c_in, b_out, acc):
        if limit and len(results) >= limit: return
        if i == m:
            if not odd:
                if c_in == b_out:
                    half = tuple(acc); results.append(half + half[::-1])
            else:
                t = target_full[m]
                if t & 1: return
                y_mid = t >> 1
                if y_mid >= 10: return
                p = y_mid + 10 * b_out - c_in
                p_min = 2 if m == 0 else 0
                if p_min <= p <= 18 and (p & 1) == 0 and (p + c_in) // 10 == b_out and (p + c_in) % 10 == y_mid:
                    half = tuple(acc) + (p,); results.append(half + half[:-1][::-1])
            return
        t = target_full[i]; p_min = 1 if i == 0 else 0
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
    if Lt >= 2:
        L1 = Lt - 1; m1 = L1 // 2; odd1 = (L1 % 2 == 1)
        def dfs1(i, c_in, b_out, s_in, acc):
            if limit and len(results) >= limit: return
            if i == m1:
                if not odd1:
                    if c_in == b_out and 2 * s_in == target_full[m1]:
                        half = tuple(acc); results.append(half + half[::-1])
                else:
                    t = target_full[m1]; y_mid = t - s_in
                    if 0 <= y_mid <= 9:
                        p = y_mid + 10 * b_out - c_in
                        p_min = 2 if m1 == 0 else 0
                        if p_min <= p <= 18 and (p & 1) == 0 and (p + c_in) // 10 == b_out and (p + c_in) % 10 == y_mid:
                            half = tuple(acc) + (p,); results.append(half + half[:-1][::-1])
                return
            t = target_full[i]; y_lo = t - s_in
            if y_lo < 0 or y_lo > 9: return
            p_min = 1 if i == 0 else 0
            for c_next in (0, 1):
                p = y_lo + 10 * c_next - c_in
                if p < p_min or p > 18 or (p + c_in) // 10 != c_next: continue
                for b_in in (0, 1):
                    if (p + b_in) // 10 != b_out: continue
                    acc.append(p); dfs1(i + 1, c_next, b_in, (p + b_in) % 10, acc); acc.pop()
        dfs1(0, 0, 1, 1, [])
    return sorted(set(results))

def z_str_to_y_ps(z_str):
    z = [int(ch) for ch in z_str]
    c = [0]
    for zi in z[:-1]: c.append(zi - c[-1])
    assert c[-1] == z[-1]
    return tuple(11 * ci for ci in c[1:])

# Notice in 121_a7_b0 (depth 13):
# step 12: (11,11,0...) -> step 11: (5,15,9...) -> step 10: (2,17,14,9...) -> step 9: (1,8,17,9...)
# -> step 8: (10,7,9,9...) -> step 7: (9,17,1,8...) -> step 6: (4,18,10,3...) -> step 5: (2,9,5,1...)
# -> step 4: (1,4,12,10...) -> step 3: (10,3,9,1...) -> step 2: (5,1,14,10...) -> step 1: (2,10,16,14...)
# -> step 0: (1,5,8,7...)!
# Why did beam search miss depth 13 on a=7? Because it only kept p_0 high and limited preds to 80!
# Better heuristic: do NOT cap full_exact_preds until we check if the prefix matches the live doubling orbit,
# OR use a prefix-constrained exact solver that ONLY explores predecessors whose first 3 columns stay in the
# 3-column cycle (5,2,x)->(10,4,x)->(1,5,x)->(2,11,x) OR have a 3-step predecessor!
# Even simpler: at each depth, filter preds to those whose 4-column prefix has >=1 4-column predecessor at depth 4!
from functools import lru_cache
@lru_cache(maxsize=None)
def backward_k4(target):
    res = set()
    def dfs0(i, c_in, b_out, acc):
        if i == 4: res.add(tuple(acc)); return
        t = target[i]; p_min = 1 if i == 0 else 0
        for cn in (0,1):
            for bi in (0,1):
                num = t + 10*(b_out+cn) - c_in - bi
                if num < 0 or (num & 1): continue
                p = num >> 1
                if p_min <= p <= 18 and (p+c_in)//10==cn and (p+bi)//10==b_out and (p+c_in)%10+(p+bi)%10==t:
                    acc.append(p); dfs0(i+1, cn, bi, acc); acc.pop()
    dfs0(0,0,0,[])
    def dfs1(i, c_in, b_out, s_in, acc):
        if i == 4: res.add(tuple(acc)); return
        t = target[i]; y_lo = t - s_in
        if y_lo < 0 or y_lo > 9: return
        p_min = 1 if i == 0 else 0
        for cn in (0,1):
            p = y_lo + 10*cn - c_in
            if p_min <= p <= 18 and (p+c_in)//10==cn:
                for bi in (0,1):
                    if (p+bi)//10==b_out:
                        acc.append(p); dfs1(i+1, cn, bi, (p+bi)%10, acc); acc.pop()
    dfs1(0,0,1,1,[])
    return tuple(res)

@lru_cache(maxsize=None)
def k4_can_go_back(p4, steps):
    if steps == 0: return True
    for pr in backward_k4(p4):
        if k4_can_go_back(pr, steps - 1):
            return True
    return False

def guided_deep_special(z_str, max_depth=25, beam_width=200):
    y_ps = z_str_to_y_ps(z_str)
    frontier = [(y_ps, [y_ps])]
    visited = {y_ps}
    best = (1, [y_ps])
    for d in range(2, max_depth + 1):
        nxt_alive = []
        nxt_dead = []
        for v, path in frontier:
            # Generate preds using prefix-pruned dfs (only accept branches whose first 4 cols are k4-alive if possible!)
            preds = full_exact_preds(v, limit=1200)
            for u in preds:
                if is_pal_ps(u) or u in visited: continue
                visited.add(u)
                if k4_can_go_back(u[:4], 4):
                    nxt_alive.append((u, [u] + path))
                else:
                    nxt_dead.append((u, [u] + path))
        if nxt_alive:
            best = (d, nxt_alive[0][1])
            # Deduplicate by u[:6] to keep diverse outer prefixes in beam!
            by_pref = {}
            for u, pth in nxt_alive:
                key = u[:6]
                if key not in by_pref:
                    by_pref[key] = (u, pth)
            # Fill up to beam_width
            chosen = list(by_pref.values())[:beam_width]
            if len(chosen) < beam_width:
                seen_u = {u for u, _ in chosen}
                for u, pth in nxt_alive:
                    if u not in seen_u:
                        chosen.append((u, pth)); seen_u.add(u)
                        if len(chosen) >= beam_width: break
            frontier = chosen
        elif nxt_dead:
            best = (d, nxt_dead[0][1])
            frontier = nxt_dead[:beam_width]
        else:
            break
    return best

for a in [7, 9, 11, 13]:
    z = "121" + "0"*a + "121121" + "0"*a + "121"
    d, path = guided_deep_special(z, max_depth=26, beam_width=150)
    seed_int = ps_to_concrete_int(path[0])
    cur = seed_int; real_hit = None
    for s in range(1, d + 5):
        cur = T_int(cur)
        if is_pal_int(cur):
            real_hit = (s, cur); break
    log(f"  [GUIDED] 121_a{a:2d}_b0 (L_z={len(z):2d}): depth={d:2d}, verified_first_hit={real_hit[0] if real_hit else None}, z_match={str(real_hit[1])==z if real_hit else False}, u0[:6]={path[0][:6]}")

# ==============================================================================
# PART 3: 196 Statistical/Structural Diagnostic + 3-Step Width-3 Interior Witness Census
# ==============================================================================
log("\n=== PART 3: 196 Interior Statistics (t=100..1500) & 3-Step Width-3 Witness Census ===")
x = 196
for _ in range(100): x = T_int(x)
ps_counts = [0] * 19
pair_adj = {}
tot_cols = 0
tot_adj = 0
sum_p = 0; sum_p2 = 0; sum_adj_prod = 0
g_ones = 0
for t in range(100, 1500):
    ps = ps_int(x)
    L = len(ps)
    # Use half (independent columns: 0 .. L//2 - 1)
    m = L // 2
    for i in range(m):
        p = ps[i]
        ps_counts[p] += 1
        tot_cols += 1
        sum_p += p; sum_p2 += p*p
        if i + 1 < m:
            sum_adj_prod += p * ps[i+1]
            tot_adj += 1
    nxt = T_int(x)
    if len(str(nxt)) > L: g_ones += 1
    x = nxt

# Compare against theoretical uniform digits (0..9)^2:
# P(d1+d2 = p) = (p+1)/100 for p<=9, (19-p)/100 for p>=10; E[p]=9, Var[p]=16.5!
theo = [(p+1)/100 if p <= 9 else (19-p)/100 for p in range(19)]
emp = [c / tot_cols for c in ps_counts]
chi2 = sum((ps_counts[p] - tot_cols * theo[p])**2 / (tot_cols * theo[p]) for p in range(19))
mean_p = sum_p / tot_cols
var_p = sum_p2 / tot_cols - mean_p**2
corr_adj = (sum_adj_prod / tot_adj - mean_p**2) / var_p
log(f"196 (t=100..1499, {tot_cols} half-columns): g=1 frac = {g_ones/1400:.4f}")
log(f"  E[p]={mean_p:.4f} (theo 9.0000), Var[p]={var_p:.4f} (theo 16.5000), adj_corr={corr_adj:.5f}")
log(f"  Chi-squared vs exact uniform (df=18): {chi2:.2f}")
log(f"  Emp vs Theo (p=0..18): " + ", ".join(f"{p}:{emp[p]:.3f}/{theo[p]:.2f}" for p in range(19)))

# Exact 3-step unconditional interior witness count at width w=3 (out of 6,859 blocks):
def block_next(B, a, b, g):
    w = len(B)
    lo = [a]
    for r in range(w): lo.append((B[r] + lo[-1]) // 10)
    hi = [b]
    for r in range(w): hi.append((B[w - 1 - r] + hi[-1]) // 10)
    ylo = [(B[r] + lo[r]) % 10 for r in range(w)]
    yhi = [(B[r] + hi[w - 1 - r]) % 10 for r in range(w)]
    if g == 0: return tuple(ylo[r] + yhi[r] for r in range(w))
    else: return tuple(ylo[r + 1] + yhi[r] for r in range(w - 1))

# Step 1 witnesses (width w): a block B kills T(n) iff NOT Free(B) AND NOT Special(B)
# Wait: at step 2 (kills T^2(n)), B of width w kills T^2(n) iff for all (a,b,g) in {0,1}^3:
#   g=0 -> block_next(B,a,b,0) is NOT Free AND NOT Special
#   g=1 -> block_next(B,a,b,1) is NOT Free (since g=1 -> next step CANNOT be Special!)
# At step 3 (kills T^3(n)), B of width 3 kills T^3(n) iff for all (a1,b1,g1):
#   B1 = block_next(B, a1, b1, g1) [width 3 if g1=0, width 2 if g1=1] is a 2-step witness!
#   (Notice: if g1=1, B1 has width 2, AND we already know which width-2 blocks are 2-step witnesses!)
def is_free_b(B): return all(x < 10 for x in B)
def is_spec_b(B): return all(x in (0, 11) for x in B)

wit2_w2 = set()
for B in product(range(19), repeat=2):
    ok_kill = True
    for a in (0,1):
        for b in (0,1):
            n0 = block_next(B, a, b, 0)
            if is_free_b(n0) or is_spec_b(n0): ok_kill = False
            n1 = block_next(B, a, b, 1)
            if is_free_b(n1): ok_kill = False
    if ok_kill: wit2_w2.add(B)

wit2_w3 = set()
for B in product(range(19), repeat=3):
    ok_kill = True
    for a in (0,1):
        for b in (0,1):
            n0 = block_next(B, a, b, 0)
            if is_free_b(n0) or is_spec_b(n0): ok_kill = False
            n1 = block_next(B, a, b, 1)
            if is_free_b(n1): ok_kill = False
    if ok_kill: wit2_w3.add(B)

wit3_w3 = set()
for B in product(range(19), repeat=3):
    ok_kill = True
    for a in (0,1):
        for b in (0,1):
            if block_next(B, a, b, 0) not in wit2_w3: ok_kill = False; break
            if block_next(B, a, b, 1) not in wit2_w2: ok_kill = False; break
        if not ok_kill: break
    if ok_kill: wit3_w3.add(B)

log(f"Unconditional interior witnesses: 2-step w=2: {len(wit2_w2)}/361 | 2-step w=3: {len(wit2_w3)}/6859 | 3-step w=3: {len(wit3_w3)}/6859")
if wit3_w3:
    log(f"  Sample 3-step w=3 witnesses (first 15): {sorted(wit3_w3)[:15]}")

# ==============================================================================
# PART 4: Base-9 vs Base-10 vs Base-11 vs Base-13 Self-Mirror Lattice Reconnaissance!
# ==============================================================================
log("\n=== PART 4: Why Bases 9, 11, 13 Admit Lychrel Lattices & Base 10 Resists ===")
# In base B, a periodic bulk word (p_0, ..., p_{m-1}) repeated infinitely has exact 1-step map
# (for fixed overflow g in {0, 1}) determined by the circular carry chain!
# Wait: for a self-mirror (palindromic) periodic word of period m in base B:
# Check for small periods m = 1, 2, 3, 4 in bases B in [2, 8, 9, 10, 11, 13]:
# How many periodic orbits exist on the ring Z/mZ that AVOID Free (all p_i < B) and Special (all p_i in {0, B+1})?!
def ring_step(B_base, row, g):
    """Exact 1-step map on a periodic pair-sum ring of period m in base B_base.
    Returns list of possible next rows (for consistent circular carry fixed points)."""
    m = len(row)
    # Find all consistent circular carry cycles c[0..m-1] for forward scan on row
    # Wait: for a periodic word ... w w w ..., carry c[0] -> c[m] == c[0]!
    # And for the mirror ... w^R w^R ..., high carry b[0] -> b[m] == b[0]!
    lo_cands = []
    for c0 in (0, 1):
        c = [c0]
        for i in range(m):
            c.append((row[i] + c[-1]) // B_base)
        if c[m] == c0:
            lo_cands.append(c[:m])
    rev_row = row[::-1]
    hi_cands = []
    for b0 in (0, 1):
        b = [b0]
        for i in range(m):
            b.append((rev_row[i] + b[-1]) // B_base)
        if b[m] == b0:
            # b[j] enters rev_row[j] = row[m-1-j], so carry entering row[i] from high side is b[m-1-i]!
            hi_cands.append([b[m - 1 - i] for i in range(m)])
    outs = set()
    for lo in lo_cands:
        for hi in hi_cands:
            ylo = [(row[i] + lo[i]) % B_base for i in range(m)]
            yhi = [(row[i] + hi[i]) % B_base for i in range(m)]
            if g == 0:
                outs.add(tuple(ylo[i] + yhi[i] for i in range(m)))
            else:
                # Overflow shifts low vs high by 1: p'_i = ylo[i] + yhi[(i-1)%m]
                outs.add(tuple(ylo[i] + yhi[(i - 1) % m] for i in range(m)))
    return outs

for B_base in (2, 8, 9, 10, 11, 13):
    # Check period m=2 (and m=3 for small bases) for SAFE pure g=1 cycles or alternating g=(1,0) cycles!
    # Wait: if row is constant (m=1):
    m1_safe_g1 = 0
    for p in range(2*B_base - 1):
        # check if p -> p under g=1 or g=0, safe
        pass
    # Check period m=2: all (2B-1)^2 pairs, check cycles under FIXED g=1, and FIXED g=0, and alternating (1,0)
    states2 = list(product(range(2*B_base - 1), repeat=2))
    safe2 = {r for r in states2 if not all(x < B_base for x in r) and not all(x in (0, B_base+1) for x in r)}
    # Under g=1 only (pure overflow shift):
    # Count states in safe2 that can stay in safe2 forever under g=1 (greatest fixpoint!)
    cur_g1 = set(safe2)
    while True:
        nxt = {r for r in cur_g1 if any(img in cur_g1 for img in ring_step(B_base, r, 1))}
        if len(nxt) == len(cur_g1): break
        cur_g1 = nxt
    # Under alternating g=1, then g=0 (period 2 overflow stream `10`):
    cur_10 = set(safe2)
    while True:
        nxt = set()
        for r in cur_10:
            ok = False
            for r1 in ring_step(B_base, r, 1):
                if r1 in safe2:
                    for r2 in ring_step(B_base, r1, 0):
                        if r2 in cur_10:
                            ok = True; break
                if ok: break
            if ok: nxt.add(r)
        if len(nxt) == len(cur_10): break
        cur_10 = nxt
    log(f"Base {B_base:2d} (ring period m=2): safe_states={len(safe2):3d}, eternal_safe(g=1)={len(cur_g1):3d}, eternal_safe(g=10)={len(cur_10):3d}")

log("DONE!")
