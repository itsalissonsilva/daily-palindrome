"""
Multi-Frontier Deep Exploration:
Part 1: Prefix-locked exact backward solver pushing Case II (Special) `1210^a 121121 0^a 121`
        past depth 13 to depth 17, 21, 25+ (testing unbounded first-hit Case II depth!).
Part 2: Stress-testing Energy Persistence G = Q - 9S and EnergyTransfer B(L), B(L+1)
        on the world-record delayed palindromes (d=24, 55, 261, 293), AND searching for
        a strictly stronger additive potential Phi(n) = sum phi(p_i)!
Part 3: Investigating `18^w` (why 18^10 was unhealed in 500 random wrappings: check 9^w and deliberate wrappings!).
Part 4: Testing whether P196 `leadone` prefixes `1102` and `1220` (0 real Free hits in 1..150,000!)
        close completely at k=6 or k=7 (since their Special branch is already 1-step IMPOSSIBLE!).
"""
from functools import lru_cache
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
        s = p[i]; d_hi = min(9, s)
        ds[i] = s - d_hi; ds[L - 1 - i] = d_hi
    if L % 2 == 1: ds[m] = p[m] // 2
    return int("".join(str(d) for d in ds[::-1]))

def z_str_to_y_ps(z_str):
    z = [int(ch) for ch in z_str]
    c = [0]
    for zi in z[:-1]: c.append(zi - c[-1])
    assert c[-1] == z[-1]
    return tuple(11 * ci for ci in c[1:])

# ==============================================================================
# PART 1: Prefix-Locked Exact Push of Case II (Special) Beyond Depth 13!
# ==============================================================================
log("=== PART 1: Prefix-Locked Exact Push of Case II (Special) Beyond Depth 13 ===")

def full_exact_preds_pref(target_full, required_prefix=None, limit=400):
    """Exact full-length backward solver with optional exact outer prefix lock `required_prefix`."""
    Lt = len(target_full); results = []
    req_len = len(required_prefix) if required_prefix else 0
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
                if (2 if m==0 else 0) <= p <= 18 and (p&1)==0 and (p+c_in)//10==b_out and (p+c_in)%10==y_mid:
                    half = tuple(acc) + (p,); results.append(half + half[:-1][::-1])
            return
        t = target_full[i]; p_min = 1 if i == 0 else 0
        for cn in (0, 1):
            for bi in (0, 1):
                num = t + 10 * (b_out + cn) - c_in - bi
                if num < 0 or (num & 1): continue
                p = num >> 1
                if p < p_min or p > 18: continue
                if i < req_len and p != required_prefix[i]: continue
                if (p + c_in) // 10 != cn or (p + bi) // 10 != b_out: continue
                if (p + c_in) % 10 + (p + bi) % 10 != t: continue
                acc.append(p); dfs0(i + 1, cn, bi, acc); acc.pop()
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
                        if (2 if m1==0 else 0) <= p <= 18 and (p&1)==0 and (p+c_in)//10==b_out and (p+c_in)%10==y_mid:
                            half = tuple(acc) + (p,); results.append(half + half[:-1][::-1])
                return
            t = target_full[i]; y_lo = t - s_in
            if y_lo < 0 or y_lo > 9: return
            p_min = 1 if i == 0 else 0
            for cn in (0, 1):
                p = y_lo + 10 * cn - c_in
                if p < p_min or p > 18 or (p + c_in) // 10 != cn: continue
                if i < req_len and p != required_prefix[i]: continue
                for bi in (0, 1):
                    if (p + bi) // 10 != b_out: continue
                    acc.append(p); dfs1(i + 1, cn, bi, (p + bi) % 10, acc); acc.pop()
        dfs1(0, 0, 1, 1, [])
    return sorted(set(results))

# Known depth-13 spine (from depth 2 back to depth 13, outer 4 cols):
SPINE_121 = [
    (5, 15, 9, 9),    # d=2 (x)
    (2, 17, 14, 9),   # d=3
    (1, 8, 17, 9),    # d=4  <-- critical p_3 = 9!
    (10, 7, 9, 9),    # d=5
    (9, 17, 1, 8),    # d=6
    (4, 18, 10, 3),   # d=7
    (2, 9, 5, 1),     # d=8
    (1, 4, 12, 10),   # d=9
    (10, 3, 9, 1),    # d=10
    (5, 1, 14, 10),   # d=11
    (2, 10, 16, 14),  # d=12
    (1, 5, 8, 7),     # d=13
]

# And ALSO check the exact k=4 preds of (1,5,8,7) -> (10,4,13,3) -> (5,2,6,11) -> (2,11,2,15) -> (1,5,11,7) -> (10,4,16,9) -> (5,2,8,4)!
# Let's run prefix-locked search along SPINE_121 for a = 7, 9, 11, 13, and after d=13 unlock prefix to see how deep it goes!
for a in [7, 9, 11, 13]:
    z = "121" + "0"*a + "121121" + "0"*a + "121"
    y_ps = z_str_to_y_ps(z)
    # Lock to SPINE_121 for steps 2..13, keeping up to 60 diverse nodes per depth (preferring interior 9s!)
    frontier = [(y_ps, [y_ps])]
    best = (1, [y_ps])
    for d in range(2, 30):
        req = SPINE_121[d - 2] if (d - 2) < len(SPINE_121) else None
        nxt = []
        seen = set()
        for v, pth in frontier:
            # When unlocked (d >= 14), try ALL preds (no dead prefix filter, just sort by has-preds!)
            preds = full_exact_preds_pref(v, required_prefix=req, limit=300)
            for u in preds:
                if is_pal_ps(u) or u in seen: continue
                seen.add(u)
                nxt.append((u, [u] + pth))
        if not nxt:
            break
        # Score: for d < 13 prefer MORE 9s in interior (preserves carry reservoir!); for d >= 13 prefer nodes that actually have preds!
        if d < 13:
            nxt.sort(key=lambda t: (-t[0].count(9), t[0]))
        else:
            scored = []
            for u, pth in nxt[:400]:
                # Quick check: does u have a next pred?
                c_next = len(full_exact_preds_pref(u, required_prefix=None, limit=2))
                scored.append((c_next, u[0] != 1, u, pth))
            scored.sort(key=lambda t: (-t[0], not t[1]))
            nxt = [(u, pth) for _, _, u, pth in scored]
        best = (d, nxt[0][1])
        frontier = nxt[:50]
    seed_int = ps_to_concrete_int(best[1][0])
    cur = seed_int; real_hit = None
    for s in range(1, best[0] + 5):
        cur = T_int(cur)
        if is_pal_int(cur): real_hit = (s, cur); break
    log(f"  [SPINE-LOCKED] 121_a{a:2d}_b0 (L_z={len(z):2d}): MAX DEPTH = {best[0]:2d}, verified_first_hit = {real_hit[0] if real_hit else None}, z_match={str(real_hit[1])==z if real_hit else False}")
    if best[0] >= 14:
        log(f"    *** NEW ALL-TIME RECORD CASE II (SPECIAL) DEPTH = {best[0]}!! ***")
        log(f"    Concrete seed ({len(str(seed_int))} digits): {seed_int}")
        for si, row in enumerate(best[1][:6]):
            log(f"      step {si:2d} (L={len(row):2d}): {row[:10]}...")

# ==============================================================================
# PART 2: Stress-Testing Energy Persistence G = Q - 9S & EnergyTransfer B(w)
# ==============================================================================
log("\n=== PART 2: Stress-Testing G = Q - 9S & EnergyTransfer B(w) on World-Record Delayed Hits ===")

def energy_G(ps):
    return sum(p * (p - 9) for p in ps)

def energy_transfer_B(ps, phi=lambda u: u * (u - 9)):
    """Exact EnergyTransfer lower bound B(L) and B(L+1) from ENERGY_PERSISTENCE.md."""
    L = len(ps)
    A = []
    for i in range(L):
        if i == 0:
            A.append([ps[0] % 10])
        else:
            prev = ps[i - 1]
            if prev < 9:
                A.append([ps[i] % 10])
            elif prev > 9:
                A.append([(ps[i] + 1) % 10])
            else:
                A.append([ps[i] % 10, (ps[i] + 1) % 10])
    # B(L):
    bL = 0
    for i in range(L):
        bL += min(phi(a + b) for a in A[i] for b in A[L - 1 - i])
    # B(L+1): append A_L = [1]
    A_ov = A + [[1]]
    bL1 = 0
    for i in range(L + 1):
        bL1 += min(phi(a + b) for a in A_ov[i] for b in A_ov[L - i])
    return bL, bL1

for label, seed, hit_d in [
    ("89 (d=24)", 89, 24),
    ("10911 (d=55)", 10911, 55),
    ("1186060307891929990 (d=261)", 1186060307891929990, 261),
    ("1000206827388999999095750 (d=293)", 1000206827388999999095750, 293),
]:
    x = seed
    G_vals = []
    BL_vals = []
    BL1_vals = []
    last_G_le0_before_end = -1
    max_pos_run = 0; cur_run = 0
    max_Bpos_run = 0; cur_Brun = 0
    for t in range(hit_d):
        ps = ps_int(x)
        g_val = energy_G(ps)
        bL, bL1 = energy_transfer_B(ps)
        G_vals.append((t, len(ps), g_val, bL, bL1))
        if t < hit_d - 1:
            if g_val > 0:
                cur_run += 1
                if cur_run > max_pos_run: max_pos_run = cur_run
            else:
                cur_run = 0
                last_G_le0_before_end = t
            if bL > 0 and bL1 > 0:
                cur_Brun += 1
                if cur_Brun > max_Bpos_run: max_Bpos_run = cur_Brun
            else:
                cur_Brun = 0
        x = T_int(x)
    log(f"\n{label}:")
    log(f"  Max consecutive G>0 run before hit: {max_pos_run} | Last G<=0 before hit-1: t={last_G_le0_before_end}")
    log(f"  Max consecutive (B(L)>0 & B(L+1)>0) run: {max_Bpos_run}")
    log(f"  Last 8 steps (t, L, G, B(L), B(L+1)):")
    for t, L, gv, bL, bL1 in G_vals[-8:]:
        log(f"    t={t:3d} (d-{hit_d-t:2d}) L={L:3d}: G={gv:6d} (G/L={gv/L:6.2f}) | B(L)={bL:6d}, B(L+1)={bL1:6d}")

# Also test alternative additive potentials phi(p) on 196 (t=0..500) vs 1186060307891929990 (t=255..260)!
# Notice: for Phi(n) > 0 to exclude Free, we ONLY need phi(p) <= 0 for p <= 9!
# To exclude Special at t+1 (where all p' <= 4), we ONLY need phi(p) <= 0 for p <= 4 (automatic!)
# What if phi(p) = 0 for p <= 9 and phi(p) = 1 for p >= 10? That's just ge10 > 0!
# Wait: why did ENERGY_PERSISTENCE use p(p-9) instead of ge10 > 0?
# Because for p(p-9), B(L) > 0 and B(L+1) > 0 can be POSITIVE even when some A_i has 0!
# Let's test `phi_hinge(p) = max(0, p - 9)` vs `phi_quad(p) = p*(p-9)` vs `phi_sharp(p) = (p-9) if p>=10 else -1`!
log("\nComparing potentials on 196 (t=0..400): last step with Phi <= 0, and last step with B_phi <= 0:")
potentials = [
    ("Q-9S: p(p-9)", lambda p: p * (p - 9)),
    ("Hinge: max(0,p-9) [Wait: >0 iff ge10>0]", lambda p: max(0, p - 9)),
    ("Linear: p - 9", lambda p: p - 9),
    ("Convex3: p^2*(p-9)", lambda p: p * p * (p - 9)),
    ("Asym1: 20*(p-9) if p>9 else p-9", lambda p: 20*(p-9) if p > 9 else p - 9),
    ("SharpW: +100 if p>=10 else -1", lambda p: 100 if p >= 10 else -1),
]
orb196 = []
x = 196
for t in range(401):
    orb196.append(ps_int(x))
    x = T_int(x)

for pname, phi in potentials:
    last_phi_le0 = -1
    last_B_le0 = -1
    for t, ps in enumerate(orb196):
        val = sum(phi(p) for p in ps)
        if val <= 0: last_phi_le0 = t
        bL, bL1 = energy_transfer_B(ps, phi)
        if bL <= 0 or bL1 <= 0: last_B_le0 = t
    log(f"  {pname:42s}: last Phi<=0 at t={last_phi_le0:3d} | last B<=0 at t={last_B_le0:3d}")

# ==============================================================================
# PART 3: Investigating `18^w` (`9^w`) — why did 18^10 resist 500 random wrappings?
# ==============================================================================
log("\n=== PART 3: Investigating 9^w (`18^w` pair-sums) for w = 1..25 ===")
for w in range(1, 21):
    n = int("9" * w)
    cur = n; hit = None
    for d in range(1, 200):
        cur = T_int(cur)
        if is_pal_int(cur): hit = (d, len(str(cur))); break
    log(f"  9^{w:2d} (L={w:2d}): first pal hit = {hit}")

# ==============================================================================
# PART 4: Check whether `1102` and `1220` (ZERO real Free hits in 1..150,000!) close at k=6!
# ==============================================================================
log("\n=== PART 4: Testing Free-Branch k=6 Closure for `1102` and `1220` ===")
@lru_cache(maxsize=None)
def backward_k_preds(target: tuple) -> tuple:
    k = len(target); res = set()
    def dfs0(i, c_in, b_out, acc):
        if i == k: res.add(tuple(acc)); return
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
        if i == k: res.add(tuple(acc)); return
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
    return tuple(sorted(res))

def check_k_acyclic(seeds, max_nodes=25000):
    visited = set(seeds); adj = {}; frontier = list(seeds); d = 0; capped = False
    while frontier:
        d += 1; nxt = []
        for u in frontier:
            ps = backward_k_preds(u); adj[u] = ps
            for p in ps:
                if p not in visited:
                    visited.add(p); nxt.append(p)
                    if len(visited) >= max_nodes: capped = True; break
            if capped: break
        if capped: break
        frontier = nxt
    if capped: return ("CAPPED", len(visited), d)
    rev = {u: [] for u in visited}
    for u, ps in adj.items():
        for p in ps: rev[p].append(u)
    rem = {u: len(adj[u]) for u in visited}; rank = {}
    q = [u for u in visited if rem[u] == 0]
    for u in q: rank[u] = 0
    idx = 0
    while idx < len(q):
        u = q[idx]; idx += 1
        for v in rev[u]:
            rem[v] -= 1
            if rem[v] == 0:
                rank[v] = max((rank[p] for p in adj[v]), default=-1) + 1
                q.append(v)
    if all(s in rank for s in seeds):
        return ("ACYCLIC", len(visited), max(rank[s] for s in seeds))
    return ("CYCLIC", len(visited), len(visited) - len(rank))

for pref in ("1102", "1220"):
    digs = tuple(int(c) for c in pref)
    # Check each of the 10 k=5 children individually!
    closed5 = []
    open5 = []
    for d5 in range(10):
        st = check_k_acyclic([digs + (d5,)], max_nodes=8000)
        if st[0] == "ACYCLIC": closed5.append((d5, st[1], st[2]))
        else: open5.append((d5, st))
    log(f"  {pref} k=5 children: CLOSED={len(closed5)}/10 {closed5}, OPEN={len(open5)}/10 {[x[0] for x in open5]}")
    # Check k=6 on the first 2 open k=5 children
    for d5, _ in open5[:2]:
        c6 = []
        for d6 in range(10):
            st6 = check_k_acyclic([digs + (d5, d6)], max_nodes=5000)
            if st6[0] == "ACYCLIC": c6.append((d6, st6[1], st6[2]))
        log(f"    {pref}{d5}* k=6: CLOSED={len(c6)}/10 {c6[:5]}")

log("DONE!")
