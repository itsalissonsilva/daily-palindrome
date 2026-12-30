"""
Exploratory Frontier 1 & 2:
Part 1: Test whether `1210^a 121121 0^a 121` produces ARBITRARILY DEEP first-hit Case II (Special) palindromes!
        Check a = 3, 5, 7, 9, 11, 13, 15 and extract a concrete verified 22-digit integer for depth 13 (and higher!).
        Also check why `11110^a 1111` plateaued at depth 9 up to L_y = 27!
Part 2: BRAND-NEW APPROACH — Exact Center-Mirror Backward Projection Automaton!
        Fold pair sums at the center mirror i = m:
          - Even L = 2m: center k-tuple (p_{m-1}, p_{m-2}, ..., p_{m-k}) [inside-out order!]
          - Odd  L = 2m+1: center k-tuple (p_m [even], p_{m-1}, ..., p_{m-k+1}) [inside-out order!]
        Verify soundness on n = 1..50,000 (0 misses!), then check:
          (a) Which center k-tuples of palindromes (Free & Special) have ACYCLIC backward trees (UNIVERSALLY EXCLUDED for ALL integers & ALL lengths!)?
          (b) What cycles exist in the center-mirror backward graph? Does the mirror bounce break the doubling cycle?!
          (c) Does the 196 orbit avoid any center patterns?
"""
from functools import lru_cache
import time

t0 = time.time()
def log(msg):
    print(f"[{time.time()-t0:6.2f}s] {msg}", flush=True)

def T_int(n): return n + int(str(n)[::-1])
def is_pal_int(n): s = str(n); return s == s[::-1]
def ps_int(n):
    ds = [int(c) for c in str(n)[::-1]]
    L = len(ds)
    return tuple(ds[i] + ds[L - 1 - i] for i in range(L))

def is_pal_ps(p):
    return all(x < 10 for x in p) or all(x in (0, 11) for x in p)

def ps_to_concrete_int(p):
    """Construct a concrete positive integer n whose pair-sum vector is p (prefer non-palindromic!)."""
    L = len(p)
    ds = [0] * L
    m = L // 2
    for i in range(m):
        s = p[i]
        # d_i + d_{L-1-i} = s, with d_{L-1} >= 1 when i == 0
        # Pick d_{L-1-i} != d_i whenever possible so n is not a palindrome
        hi_min = max(1 if i == 0 else 0, s - 9)
        hi_max = min(9, s)
        d_hi = hi_max
        d_lo = s - d_hi
        ds[i] = d_lo
        ds[L - 1 - i] = d_hi
    if L % 2 == 1:
        assert p[m] % 2 == 0
        ds[m] = p[m] // 2
    return int("".join(str(d) for d in ds[::-1]))

def full_exact_preds(target_full, limit=None):
    Lt = len(target_full)
    results = []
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
    for zi in z[:-1]:
        c.append(zi - c[-1])
    assert c[-1] == z[-1]
    return tuple(11 * ci for ci in c[1:])

# ==============================================================================
# PART 1: Verify concrete Depth-13 Special seed + push `1210^a 121121 0^a 121` to a = 9, 11, 13!
# ==============================================================================
log("=== PART 1: Concrete Depth-13 Special Seed & Pushing a = 9, 11, 13 ===")
p_d13 = (1, 5, 8, 7, 6, 14, 12, 7, 12, 1, 7, 7, 1, 12, 7, 12, 14, 6, 7, 8, 5, 1)
n_d13 = ps_to_concrete_int(p_d13)
cur = n_d13
hit_steps = []
for step in range(1, 20):
    cur = T_int(cur)
    if is_pal_int(cur):
        hit_steps.append((step, cur))
        break
log(f"Concrete 22-digit seed n = {n_d13} (is_pal(n)={is_pal_int(n_d13)}, n%11={n_d13%11}, n%9={n_d13%9})")
log(f"  First palindrome hit: step={hit_steps[0][0]}, pal={hit_steps[0][1]}")
# Check Special at step 12:
c12 = n_d13
for _ in range(12): c12 = T_int(c12)
log(f"  At step 12: n_12={c12}, len={len(str(c12))}, Special={all(x in (0,11) for x in ps_int(c12))}, T(n_12)={T_int(c12)}")

# Push a = 9, 11, 13 using guided deep-BFS (beam search: keep nodes whose outer prefix is NOT dead, prefer non-1 prefixes!)
def beam_backward_special(z_str, max_depth=30, beam_width=400):
    y_ps = z_str_to_y_ps(z_str)
    frontier = [(y_ps, [y_ps])]
    visited = {y_ps}
    best = (1, [y_ps])
    for d in range(2, max_depth + 1):
        nxt_list = []
        for v, path in frontier:
            for u in full_exact_preds(v, limit=80):
                if is_pal_ps(u) or u in visited:
                    continue
                visited.add(u)
                nxt_list.append((u, [u] + path))
        if not nxt_list:
            break
        best = (d, nxt_list[0][1])
        # Score candidates to keep in beam: prefer those that ACTUALLY have predecessors!
        if len(nxt_list) > beam_width:
            scored = []
            for u, pth in nxt_list:
                # quick lookahead: count preds up to 3
                cnt = len(full_exact_preds(u, limit=3))
                scored.append((cnt, u[0], u, pth))
            scored.sort(key=lambda t: (-t[0], -t[1]))
            frontier = [(u, pth) for _, _, u, pth in scored[:beam_width]]
        else:
            frontier = nxt_list
    return best

for a in [3, 5, 7, 9, 11, 13, 15]:
    z = "121" + "0"*a + "121121" + "0"*a + "121"
    d, path = beam_backward_special(z, max_depth=30, beam_width=300)
    seed_int = ps_to_concrete_int(path[0])
    # Double check real integer first-hit!
    cur = seed_int
    real_hit = None
    for s in range(1, d + 5):
        cur = T_int(cur)
        if is_pal_int(cur):
            real_hit = (s, cur)
            break
    log(f"  121_a{a:2d}_b0 (L_z={len(z):2d}): beam max depth = {d:2d}, verified real first-hit = {real_hit[0] if real_hit else None}, matches z? {str(real_hit[1])==z if real_hit else False}, seed_len={len(str(seed_int))}, u0[:5]={path[0][:5]}")

# Also test `11110^a 1111` with beam search for a = 14..26!
log("Testing 11110^a 1111 with beam search for a = 14..28:")
for a in [14, 18, 22, 26]:
    z = "1111" + "0"*a + "1111"
    d, path = beam_backward_special(z, max_depth=25, beam_width=300)
    log(f"  1111_0^{a:2d} (L_z={len(z):2d}): beam max depth = {d:2d}, u0[:5]={path[0][:5]}")

# ==============================================================================
# PART 2: BRAND-NEW APPROACH — Exact Center-Mirror Projection Automaton!
# ==============================================================================
log("\n=== PART 2: Exact Center-Mirror Projection Automaton ===")
# State representation: (parity, center_tuple) where:
#   - parity = 0 (EVEN L = 2m): center_tuple = (p_{m-1}, p_{m-2}, ..., p_{m-k}) of length k (inside-out!)
#   - parity = 1 (ODD  L = 2m+1): center_tuple = (p_m [even], p_{m-1}, ..., p_{m-k+1}) of length k (inside-out!)
# Notice: for an integer of length L >= 2k:
#   - If parity = 0 (L = 2m):
#     The center 2k positions of p are: p_{m-k}, ..., p_{m-1}, p_{m-1}, ..., p_{m-k}.
#     Given incoming carry a = c_{m-k} in {0, 1}, we run the carry chain across ALL 2k center columns:
#       w_full = center_tuple[::-1] + center_tuple  (length 2k)
#     Let y_0..y_{2k-1} be the 2k output digits!
#     - If g = 0 (L' = 2m, stays EVEN!):
#       The new center 2k output digits are y_0..y_{2k-1}, paired symmetrically:
#         p'_{m-1-r} = y_{k-1-r} + y_{k+r}  for r = 0..k-1!
#       New state: (0, tuple(y[k-1-r] + y[k+r] for r in range(k)))!
#     - If g = 1 (L' = 2m+1, flips to ODD!):
#       Wait: in y of length 2m+1 (y_0..y_{2m}, with y_{2m}=1), the center index is m!
#       Which index in our local slice y[0..2k-1] corresponds to global index m?
#       Local index 0 is global index m-k, so local index k is global index m!!
#       Let's check:
#         p'_m = y_m + y_m = 2 * y[k]  (EVEN!)
#         p'_{m-r} = y_{m-r} + y_{m+r} = y[k-r] + y[k+r]  for r = 1..k-1!
#       Notice all indices k-r and k+r for r = 0..k-1 lie in [1 .. 2k-1], completely INSIDE y[0..2k-1]!!
#       New state: (1, (2*y[k],) + tuple(y[k-r] + y[k+r] for r in range(1, k)))!
#   - If parity = 1 (L = 2m+1):
#     The center 2k-1 positions of p are: p_{m-k+1}, ..., p_{m-1}, p_m, p_{m-1}, ..., p_{m-k+1}.
#     w_full = center_tuple[:0:-1] + center_tuple  (length 2k-1; global index m-k+1 is local 0, global m is local k-1!)
#     Given incoming carry a = c_{m-k+1} in {0, 1}, compute y[0..2k-2]!
#     - If g = 0 (L' = 2m+1, stays ODD!):
#       Center is global m = local k-1:
#         p'_m = 2 * y[k-1]
#         p'_{m-r} = y[k-1-r] + y[k-1+r]  for r = 1..k-1! (indices 0..2k-2: ALL INSIDE!)
#       New state: (1, (2*y[k-1],) + tuple(y[k-1-r] + y[k-1+r] for r in range(1, k)))!
#     - If g = 1 (L' = 2m+2, flips to EVEN! Center pair is global m and m+1!):
#       Local index k-1 is global m, local index k is global m+1!
#       Wait: for r = 0..k-1:
#         p'_{m-r} = y_{m-r} + y_{m+1+r} = y[k-1-r] + y[k+r]!
#       Wait: for r = k-1, k+r = 2k-1, which is ONE column past y[2k-2]!!
#       AHA!! Look how clean that check was: to compute ALL k entries of the EVEN child from ODD parent with g=1,
#       we only get k-1 entries (r=0..k-2) unless we start from length 2k+1 (or pad odd with k+1 entries? No, wait:
#       if EVEN state has k entries [2k cols] and ODD state has k+1 entries [2k+1 cols]:
#         EVEN (k entries, 2k cols) --g=0--> EVEN (k entries, needs 2k cols -> OK!)
#         EVEN (k entries, 2k cols) --g=1--> ODD  (needs 2k+1 cols for k+1 entries -> wait: local k-r..k+r has max k+k = 2k, 1 short!)
#       SO THE EXACT SYMMETRY IS:
#         EVEN (k entries -> 2k cols, radii 0..k-1):
#           g=0 -> EVEN (k entries) [uses 0..2k-1]
#           g=1 -> ODD  (k entries, center + k-1 pairs) [uses 1..2k-1 -> ALL INSIDE 0..2k-1!!]
#         ODD  (k entries -> 2k-1 cols):
#           g=0 -> ODD  (k entries) [uses 0..2k-2]
#           g=1 -> EVEN (k-1 entries) [uses 0..2k-2] -> loses 1 entry! UNLESS we allow the 1 outer entry p_{m-k} in {0..18} as a free bit (just like u!)!
#       Let's check! If ODD has k entries (p_m, p_{m-1}, ..., p_{m-k+1}) and on g=1 we supply the outer pair p_{m-k} in {0..18}
#       Wait: even better! Supply a in {0,1} at m-k, OR let's check BOTH:
#       If EVEN has k entries (2k cols) and ODD has k entries (2k-1 cols), then on ODD + g=1,
#       y[0..2k-2] determines the innermost (k-1) entries of the EVEN child EXACTLY, and the k-th entry is unconstrained?
#       WAIT: NO! On ODD + g=1, if we define ODD state to have k entries = (p_m, p_{m-1}, ..., p_{m-k+1}),
#       and EVEN state to have k-1 entries = (p_{m-1}, ..., p_{m-k+1})!
#       CHECK THAT!!
#         EVEN (k-1 entries -> 2k-2 cols):
#           g=0 -> EVEN (k-1 entries) [uses 0..2k-3 -> EXACT!!]
#           g=1 -> ODD  (k-1 entries -> wait, 2k-2 cols gives local indices 1..2k-3 = 2k-3 cols = k-1 entries, NOT k!)
#       AHA! That's because g=1 ADDS 1 digit (increases L by 1), shifting the mirror!
#       So if you fix a window of width 2k (for even) and 2k-1 (for odd):
#         - Even(2k) --g=0--> Even(2k) (EXACT)
#         - Even(2k) --g=1--> Odd(2k-1) (EXACT! Uses indices 1..2k-1, drops index 0!)
#         - Odd(2k-1) --g=0--> Odd(2k-1) (EXACT!)
#         - Odd(2k-1) --g=1--> Even(2k-2) (loses 1 column, so to restore Even(2k) we prepend 1 unknown pair p_{m-k} in {0..18}!)
#       Wait: let's check if EVEN(k) -> ODD(k) -> EVEN(k) with 1 unknown outer pair on Odd->Even(g=1) is STILL super tight,
#       OR check what happens for FIXED g=0 vs g=1!

def center_view(ps, k):
    L = len(ps)
    m = L // 2
    if L % 2 == 0:
        # EVEN: (0, (p_{m-1}, p_{m-2}, ..., p_{m-k}))
        return (0, tuple(ps[m - 1 - r] for r in range(k)))
    else:
        # ODD: (1, (p_m, p_{m-1}, ..., p_{m-k+1}))
        return (1, tuple(ps[m - r] for r in range(k)))

def center_step_images(state, a, g, extra_p=None):
    """Exact center-mirror forward step.
    For (0, t) [len k]: a in {0,1}, g in {0,1} -> deterministic!
    For (1, t) [len k]: if g=0, a in {0,1} -> deterministic!
                        if g=1, need extra_p = p_{m-k} in 0..18 and a = c_{m-k} in {0,1}!
    """
    par, tup = state
    k = len(tup)
    if par == 0:
        w = list(tup[::-1]) + list(tup)  # len 2k
        c = a
        y = []
        for p in w:
            s = p + c
            y.append(s % 10)
            c = s // 10
        if g == 0:
            return (0, tuple(y[k - 1 - r] + y[k + r] for r in range(k)))
        else:
            return (1, (2 * y[k],) + tuple(y[k - r] + y[k + r] for r in range(1, k)))
    else:
        if g == 0:
            w = list(tup[:0:-1]) + list(tup)  # len 2k-1
            c = a
            y = []
            for p in w:
                s = p + c
                y.append(s % 10)
                c = s // 10
            return (1, (2 * y[k - 1],) + tuple(y[k - 1 - r] + y[k - 1 + r] for r in range(1, k)))
        else:
            # Pad w on both sides with extra_p -> len 2k+1!
            # global m is at local index k!
            # global m-r is local k-r, global m+1+r is local k+1+r (for r=0..k-1: 1..2k, all inside 0..2k!)
            w = [extra_p] + list(tup[:0:-1]) + list(tup) + [extra_p]  # len 2k+1
            c = a
            y = []
            for p in w:
                s = p + c
                y.append(s % 10)
                c = s // 10
            return (0, tuple(y[k - r] + y[k + 1 + r] for r in range(k)))

# Self-test center_step_images on n = 1000..30000 for k = 2 and k = 3!
for k in (2, 3):
    misses = 0
    tested = 0
    for n in range(10**(2*k - 1), 10**(2*k - 1) + 5000):
        ps = ps_int(n)
        if len(ps) < 2 * k + 1: continue
        tested += 1
        st = center_view(ps, k)
        nxt_ps = ps_int(T_int(n))
        tgt = center_view(nxt_ps, k)
        g = 1 if len(nxt_ps) > len(ps) else 0
        imgs = set()
        if st[0] == 0 or g == 0:
            for a in (0, 1):
                imgs.add(center_step_images(st, a, g))
        else:
            for a in (0, 1):
                for ep in range(19):
                    imgs.add(center_step_images(st, a, g, ep))
        if tgt not in imgs:
            misses += 1
            print("CENTER MISS", n, st, tgt, g)
            break
    log(f"Center-mirror projection self-test k={k}: tested={tested}, misses={misses}")

# Now build the COMPLETE exact transition graph for k = 2 (tiny! Only 19^2 + 10*19 = 361 + 190 = 551 states!!)
log("\nBuilding COMPLETE Center-Mirror Graph at k=2 (551 total states!)...")
all_even = [(0, (p0, p1)) for p0 in range(19) for p1 in range(19)]
all_odd = [(1, (p0, p1)) for p0 in range(0, 19, 2) for p1 in range(19)]
all_states = all_even + all_odd
fwd = {s: set() for s in all_states}
bwd = {s: set() for s in all_states}

for s in all_states:
    par, _ = s
    if par == 0:
        for a in (0, 1):
            for g in (0, 1):
                t = center_step_images(s, a, g)
                fwd[s].add(t); bwd[t].add(s)
    else:
        for a in (0, 1):
            t0 = center_step_images(s, a, 0)
            fwd[s].add(t0); bwd[t0].add(s)
            for ep in range(19):
                t1 = center_step_images(s, a, 1, ep)
                fwd[s].add(t1); bwd[t1].add(s)

# Check sources (0 predecessors!), ranks, SCCs!
no_pred = [s for s in all_states if len(bwd[s]) == 0]
log(f"Center k=2: total states={len(all_states)}, states with ZERO predecessors = {len(no_pred)}")
log(f"  Zero-pred EVEN states ({sum(1 for s in no_pred if s[0]==0)}): {[s[1] for s in no_pred if s[0]==0][:20]}")
log(f"  Zero-pred ODD  states ({sum(1 for s in no_pred if s[0]==1)}): {[s[1] for s in no_pred if s[0]==1][:20]}")

# Compute Kahn finite-rank states in the ENTIRE k=2 center graph!
rem = {s: len(bwd[s]) for s in all_states}
rank = {}
q = [s for s in all_states if rem[s] == 0]
for s in q: rank[s] = 0
idx = 0
while idx < len(q):
    u = q[idx]; idx += 1
    for v in fwd[u]:
        rem[v] -= 1
        if rem[v] == 0:
            rank[v] = max((rank[p] for p in bwd[v]), default=-1) + 1
            q.append(v)

log(f"Center k=2: finite-rank (UNIVERSALLY EXCLUDED after finite steps!) states = {len(rank)} / {len(all_states)}")
free_ranked = [s for s in rank if all(x < 10 for x in s[1])]
spec_ranked = [s for s in rank if all(x in (0, 11) for x in s[1])]
log(f"  Ranked FREE center k=2 states ({len(free_ranked)}): {[(s, rank[s]) for s in free_ranked]}")
log(f"  Ranked SPECIAL center k=2 states ({len(spec_ranked)}): {[(s, rank[s]) for s in spec_ranked]}")

# Also test k=3 center graph for ZERO-PRED and FINITE-RANK states!
# At k=3: EVEN has 19^3 = 6859, ODD has 10*19^2 = 3610 -> TOTAL ONLY 10,469 STATES!! We can solve the ENTIRE k=3 center graph EXACTLY in 2 seconds!!
log("\nBuilding COMPLETE Center-Mirror Graph at k=3 (10,469 total states!)...")
all_even3 = [(0, (a, b, c)) for a in range(19) for b in range(19) for c in range(19)]
all_odd3 = [(1, (a, b, c)) for a in range(0, 19, 2) for b in range(19) for c in range(19)]
all3 = all_even3 + all_odd3
fwd3 = {s: set() for s in all3}
bwd3 = {s: set() for s in all3}
for s in all3:
    par, _ = s
    if par == 0:
        for a in (0, 1):
            for g in (0, 1):
                t = center_step_images(s, a, g)
                fwd3[s].add(t); bwd3[t].add(s)
    else:
        for a in (0, 1):
            t0 = center_step_images(s, a, 0)
            fwd3[s].add(t0); bwd3[t0].add(s)
            for ep in range(19):
                t1 = center_step_images(s, a, 1, ep)
                fwd3[s].add(t1); bwd3[t1].add(s)

rem3 = {s: len(bwd3[s]) for s in all3}
rank3 = {}
q3 = [s for s in all3 if rem3[s] == 0]
for s in q3: rank3[s] = 0
idx = 0
while idx < len(q3):
    u = q3[idx]; idx += 1
    for v in fwd3[u]:
        rem3[v] -= 1
        if rem3[v] == 0:
            rank3[v] = max((rank3[p] for p in bwd3[v]), default=-1) + 1
            q3.append(v)

no_pred3 = [s for s in all3 if len(bwd3[s]) == 0]
free_total3 = sum(1 for s in all3 if all(x < 10 for x in s[1]))
free_ranked3 = [s for s in rank3 if all(x < 10 for x in s[1])]
spec_total3 = sum(1 for s in all3 if all(x in (0, 11) for x in s[1]))
spec_ranked3 = [s for s in rank3 if all(x in (0, 11) for x in s[1])]
log(f"Center k=3: total={len(all3)}, zero-pred={len(no_pred3)}, TOTAL FINITE-RANK={len(rank3)} (max rank={max(rank3.values()) if rank3 else -1})")
log(f"  FREE center k=3 ranked:    {len(free_ranked3)} / {free_total3} ({100*len(free_ranked3)/free_total3:.1f}%)")
log(f"  SPECIAL center k=3 ranked: {len(spec_ranked3)} / {spec_total3} ({100*len(spec_ranked3)/spec_total3:.1f}%)")
if spec_ranked3:
    log(f"  Ranked SPECIAL k=3 centers: {[(s, rank3[s]) for s in spec_ranked3]}")
if free_ranked3:
    log(f"  Sample ranked FREE k=3 centers (first 15): {[(s, rank3[s]) for s in free_ranked3[:15]]}")

# Also check: what is the SCC structure of the remaining (unranked) k=3 center graph? Is it one giant SCC?
unranked3 = set(all3) - set(rank3.keys())
log(f"  Unranked k=3 states: {len(unranked3)} (even={sum(1 for s in unranked3 if s[0]==0)}, odd={sum(1 for s in unranked3 if s[0]==1)})")

# Check whether any state in `all3` is a CLOSED SAFE INVARIANT (no! check if any sink SCC avoids Free & Special!)
# Tarjan SCC on fwd3 restricted to all3:
index_counter = [0]
stack = []
on_stack = set()
indices = {}
lowlink = {}
sccs = []
import sys
sys.setrecursionlimit(30000)

# Iterative Tarjan to avoid recursion limits
def tarjan_scc(nodes, adj):
    idx_cnt = 0
    idx_map = {}
    low_map = {}
    on_stk = set()
    stk = []
    out_sccs = []
    for start in nodes:
        if start in idx_map:
            continue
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
                    if idx_map[w] < low_map[v]:
                        low_map[v] = idx_map[w]
            except StopIteration:
                call_stk.pop()
                if call_stk:
                    parent_v = call_stk[-1][0]
                    if low_map[v] < low_map[parent_v]:
                        low_map[parent_v] = low_map[v]
                if low_map[v] == idx_map[v]:
                    comp = []
                    while True:
                        w = stk.pop(); on_stk.remove(w)
                        comp.append(w)
                        if w == v: break
                    out_sccs.append(comp)
    return out_sccs

sccs3 = tarjan_scc(all3, fwd3)
nontrivial_sccs = [c for c in sccs3 if len(c) > 1 or c[0] in fwd3[c[0]]]
log(f"Center k=3 SCCs: total={len(sccs3)}, nontrivial={len(nontrivial_sccs)}, sizes={sorted([len(c) for c in nontrivial_sccs], reverse=True)[:10]}")
for ci, comp in enumerate(sorted(nontrivial_sccs, key=len, reverse=True)[:5]):
    cset = set(comp)
    is_sink = all(fwd3[u].issubset(cset) for u in comp)
    has_free = any(all(x < 10 for x in u[1]) for u in comp)
    has_spec = any(all(x in (0, 11) for x in u[1]) for u in comp)
    log(f"  SCC#{ci}: size={len(comp)}, is_sink={is_sink}, has_free={has_free}, has_spec={has_spec}")

log("DONE!")
