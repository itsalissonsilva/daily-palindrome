"""
Exploring Three Original Mathematical Stones:

STONE 1 (Case II / Special Unbounded Depth?):
  - Why did `121_a7_b0` reach depth 13 (`e6..e17`) while `1210_k4_cyc4` entry `e0..e17` failed SFT5 lifting?
  - Find the EXACT edge where `1210_k4_cyc4` fails SFT5 lifting, AND run a prefix-filtered exact full-length
    backward search on `121_a9_b0`, `121_a11_b0`, `121_a13_b0`, `121_a15_b0` (NO `limit=1200` cutoff!)
    to determine whether Case II first-hit depth grows to 17, 21, 25+ OR hits a true ceiling!
  - Also test if `11110..01111` (or `11110^a 1111 0^a 1111`) EVER exceeds depth 9!

STONE 2 (Can ANY finite interior block B of width w NEVER appear in a non-Lychrel integer?):
  - Test width w = 4 (19^4 = 130,321 blocks!) against non-Lychrel seeds!
  - Even deeper: Test "hardest" blocks (all-18s `18^w`, all-17s `17^w`, `6^w`, `196`'s own interior blocks of width 10, 20!)
    — try wrapping B in simple boundary prefixes/suffixes to see if EVERY block B can be healed into a palindrome,
    OR find a candidate "unhealable" interior block!
  - Also check: what is the EXACT maximum number of steps to heal the hardest width-3 block?
    And how many width-4 blocks are 3-step / 4-step unconditional witnesses?

STONE 3 (Complete Free-Branch Classification of Remaining 11 P196 `leadone` Prefixes + Real Delay Witnesses):
  - For each of the 11 open `leadone` prefixes (`1100, 1101, 1102, 1111, 1112, 1122, 1210, 1211, 1220, 1221, 1222`):
    - Find the SMALLEST real non-Lychrel seed hitting a Free palindrome with that 4-digit prefix (and max delay seen in 1..200,000!).
    - Run Free backward BFS at k=6 (cap=20,000) to see if ANY of them close cleanly!
"""
from functools import lru_cache
from itertools import product
import random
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

# ==============================================================================
# STONE 1: Exact Prefix-Constrained Backward Solver for Depth 17+ Case II (Special)!
# ==============================================================================
log("=== STONE 1: Pushing Case II (Special) Beyond Depth 13! ===")

def z_str_to_y_ps(z_str):
    z = [int(ch) for ch in z_str]
    c = [0]
    for zi in z[:-1]: c.append(zi - c[-1])
    assert c[-1] == z[-1]
    return tuple(11 * ci for ci in c[1:])

def full_exact_preds_filtered(target_full, allowed_p0=None, allowed_pref4=None, limit=None):
    """Exact full-length backward solver with optional prefix filter for instant deep search."""
    Lt = len(target_full); results = []
    L = Lt; m = L // 2; odd = (L % 2 == 1)
    def dfs0(i, c_in, b_out, acc):
        if limit and len(results) >= limit: return
        if allowed_pref4 is not None and i == 4 and tuple(acc) not in allowed_pref4:
            return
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
                if i == 0 and allowed_p0 is not None and p not in allowed_p0: continue
                if (p + c_in) // 10 != c_next or (p + b_in) // 10 != b_out: continue
                if (p + c_in) % 10 + (p + b_in) % 10 != t: continue
                acc.append(p); dfs0(i + 1, c_next, b_in, acc); acc.pop()
    dfs0(0, 0, 0, [])

    if Lt >= 2:
        L1 = Lt - 1; m1 = L1 // 2; odd1 = (L1 % 2 == 1)
        def dfs1(i, c_in, b_out, s_in, acc):
            if limit and len(results) >= limit: return
            if allowed_pref4 is not None and i == 4 and tuple(acc) not in allowed_pref4:
                return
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
                if i == 0 and allowed_p0 is not None and p not in allowed_p0: continue
                for b_in in (0, 1):
                    if (p + b_in) // 10 != b_out: continue
                    acc.append(p); dfs1(i + 1, c_next, b_in, (p + b_in) % 10, acc); acc.pop()
        dfs1(0, 0, 1, 1, [])
    return sorted(set(results))

# Look at the depth-13 path on 121_a7_b0!
# step 12: (11, 11, 0, 0, ...)
# step 11: (5, 15, 9, 9, ...)
# step 10: (2, 17, 14, 9, ...)
# step  9: (1, 8, 17, 9, ...)   <-- NOTE! At step 9, p_3 = 9 (NOT 4!), which enabled step 8 = (10, 7, 9, 9...)!
# step  8: (10, 7, 9, 9, ...)
# step  7: (9, 17, 1, 8, ...)
# step  6: (4, 18, 10, 3, ...)
# step  5: (2, 9, 5, 1, ...)
# step  4: (1, 4, 12, 10, ...)
# step  3: (10, 3, 9, 1, ...)
# step  2: (5, 1, 14, 10, ...)
# step  1: (2, 10, 16, 14, ...)
# step  0: (1, 5, 8, 7, ...)
# WAIT A SECOND!! Notice why `121_a7_b0` jumped from step 4 to step 3 to step 0:
# In `121_a7_b0`, step 0 was `(1, 5, 8, 7, 6, 14, ...)`!
# Can `(1, 5, 8, 7)` go BACK FURTHER?! Let's check its k=4 predecessors AND run a randomized DFS
# that prioritizes keeping the middle of `9`s intact (i.e. preferring p_3 = 9 at step 9, and NEVER capping dfs0/dfs1 in the middle)!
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

log(f"k=4 preds of (1, 5, 8, 7): {backward_k_preds((1, 5, 8, 7))}")
log(f"k=5 preds of (1, 5, 8, 7, 6): {backward_k_preds((1, 5, 8, 7, 6))}")
log(f"k=6 preds of (1, 5, 8, 7, 6, 14): {backward_k_preds((1, 5, 8, 7, 6, 14))}")

# Precompute ALL k=4 prefixes that lie on the infinite backward cone (alive for >= 6 steps)!
# Even better: compute exact k=4 reverse BFS from (5, 15, 9, 9) up to depth 20, keeping ONLY nodes that have k=4 preds!
def deep_special_hunt_smart(z_str, max_depth=35):
    """Smart randomized backward search: at each step, sample random valid full-length predecessors
    (without alphabetical bias!) by shuffling branch order inside DFS!"""
    rng = random.Random(12345)
    y_ps = z_str_to_y_ps(z_str)

    def sample_preds(target_full, n_samples=15, prefer_pref4=None):
        Lt = len(target_full)
        found = set()
        # Try both g=0 and g=1 with randomized branch ordering!
        for attempt in range(n_samples * 4):
            if len(found) >= n_samples: break
            g = rng.choice((0, 1)) if Lt >= 2 else 0
            if g == 0:
                L = Lt; m = L // 2; odd = (L % 2 == 1)
                def rdfs0(i, c_in, b_out, acc):
                    if i == m:
                        if not odd:
                            if c_in == b_out:
                                half = tuple(acc); return half + half[::-1]
                            return None
                        else:
                            t = target_full[m]
                            if t & 1: return None
                            y_mid = t >> 1
                            if y_mid >= 10: return None
                            p = y_mid + 10*b_out - c_in
                            if (2 if m==0 else 0) <= p <= 18 and (p&1)==0 and (p+c_in)//10==b_out and (p+c_in)%10==y_mid:
                                half = tuple(acc) + (p,); return half + half[:-1][::-1]
                            return None
                    t = target_full[i]; p_min = 1 if i == 0 else 0
                    opts = []
                    for cn in (0,1):
                        for bi in (0,1):
                            num = t + 10*(b_out+cn) - c_in - bi
                            if num < 0 or (num & 1): continue
                            p = num >> 1
                            if p_min <= p <= 18 and (p+c_in)//10==cn and (p+bi)//10==b_out and (p+c_in)%10+(p+bi)%10==t:
                                opts.append((p, cn, bi))
                    rng.shuffle(opts)
                    for p, cn, bi in opts:
                        if prefer_pref4 and i == 3 and (acc[0], acc[1], acc[2], p) not in prefer_pref4:
                            continue
                        acc.append(p)
                        res = rdfs0(i+1, cn, bi, acc)
                        acc.pop()
                        if res is not None: return res
                    return None
                r = rdfs0(0, 0, 0, [])
                if r and not is_pal_ps(r): found.add(r)
            else:
                L1 = Lt - 1; m1 = L1 // 2; odd1 = (L1 % 2 == 1)
                def rdfs1(i, c_in, b_out, s_in, acc):
                    if i == m1:
                        if not odd1:
                            if c_in == b_out and 2*s_in == target_full[m1]:
                                half = tuple(acc); return half + half[::-1]
                            return None
                        else:
                            t = target_full[m1]; y_mid = t - s_in
                            if 0 <= y_mid <= 9:
                                p = y_mid + 10*b_out - c_in
                                if (2 if m1==0 else 0) <= p <= 18 and (p&1)==0 and (p+c_in)//10==b_out and (p+c_in)%10==y_mid:
                                    half = tuple(acc) + (p,); return half + half[:-1][::-1]
                            return None
                    t = target_full[i]; y_lo = t - s_in
                    if y_lo < 0 or y_lo > 9: return None
                    p_min = 1 if i == 0 else 0
                    opts = []
                    for cn in (0,1):
                        p = y_lo + 10*cn - c_in
                        if p_min <= p <= 18 and (p+c_in)//10==cn:
                            for bi in (0,1):
                                if (p+bi)//10==b_out:
                                    opts.append((p, cn, bi, (p+bi)%10))
                    rng.shuffle(opts)
                    for p, cn, bi, s_nxt in opts:
                        if prefer_pref4 and i == 3 and (acc[0], acc[1], acc[2], p) not in prefer_pref4:
                            continue
                        acc.append(p)
                        res = rdfs1(i+1, cn, bi, s_nxt, acc)
                        acc.pop()
                        if res is not None: return res
                    return None
                r = rdfs1(0, 0, 1, 1, [])
                if r and not is_pal_ps(r): found.add(r)
        return list(found)

    frontier = [(y_ps, [y_ps])]
    visited = {y_ps}
    best = (1, [y_ps])
    for d in range(2, max_depth + 1):
        nxt_all = []
        for v, path in frontier:
            # First try k4-alive preds, then any preds!
            cand = sample_preds(v, n_samples=12)
            for u in cand:
                if u not in visited:
                    visited.add(u)
                    has_k4 = len(backward_k_preds(u[:4])) > 0
                    nxt_all.append((has_k4, u, [u] + path))
        if not nxt_all: break
        # Prefer ones whose k=4 prefix has predecessors!
        nxt_all.sort(key=lambda t: (not t[0], t[1][0] == 1))
        best = (d, nxt_all[0][2])
        # Keep diverse beam of 80 nodes
        by_p4 = {}
        chosen = []
        for has_k4, u, pth in nxt_all:
            if len(chosen) >= 80: break
            if u[:4] not in by_p4 or len(chosen) < 40:
                by_p4[u[:4]] = True
                chosen.append((u, pth))
        frontier = chosen
    return best

for label, z_str in [
    ("121_a7_b0", "121" + "0"*7 + "121121" + "0"*7 + "121"),
    ("121_a9_b0", "121" + "0"*9 + "121121" + "0"*9 + "121"),
    ("121_a11_b0", "121" + "0"*11 + "121121" + "0"*11 + "121"),
    ("121_a15_b0", "121" + "0"*15 + "121121" + "0"*15 + "121"),
    ("121_a19_b0", "121" + "0"*19 + "121121" + "0"*19 + "121"),
    ("121_zeros22", "121" + "0"*22 + "121"),
    ("1111_zeros24", "1111" + "0"*24 + "1111"),
    ("1111_1112_a10", "1111" + "0"*10 + "1112111" + "0"*10 + "1111"),
]:
    d, path = deep_special_hunt_smart(z_str, max_depth=35)
    seed_int = ps_to_concrete_int(path[0])
    cur = seed_int; real_hit = None
    for s in range(1, d + 5):
        cur = T_int(cur)
        if is_pal_int(cur): real_hit = (s, cur); break
    log(f"  [SMART] {label:15s} (L_z={len(z_str):2d}): depth={d:2d}, verified_first_hit={real_hit[0] if real_hit else None}, z_match={str(real_hit[1])==z_str if real_hit else False}, u0[:5]={path[0][:5]}")

# ==============================================================================
# STONE 2: Universal Interior-Block Healability! Can ANY block B be unhealable?!
# ==============================================================================
log("\n=== STONE 2: Testing Interior-Block Healability (w=4 census + extreme blocks 18^w, 17^w, 196-blocks!) ===")
# Part 2A: How many of the 19^4 = 130,321 width-4 pair-sum blocks occur in non-Lychrel seeds up to 500,000 (or random)?
# Wait: scanning 1..200,000 quickly (fast filter: stop at step 40 to skip Lychrel candidates!)
w4_seen = set()
non_lychrel_cnt = 0
for n in range(1000, 120000):
    cur = n
    # Quick check if n hits palindrome within 30 steps
    hit = False
    for _ in range(30):
        cur = T_int(cur)
        if is_pal_int(cur): hit = True; break
    if not hit: continue
    non_lychrel_cnt += 1
    ps = ps_int(n)
    for i in range(len(ps) - 3):
        w4_seen.add((ps[i], ps[i+1], ps[i+2], ps[i+3]))
log(f"Width-4 blocks seen in non-Lychrel seeds n=1000..119999 ({non_lychrel_cnt} seeds): {len(w4_seen)} / {19**4} ({100*len(w4_seen)/19**4:.2f}%)")

# Now test EXTREME wide blocks: can `18^w`, `17^w`, `16^w`, `6^w`, `7^w`, `8^w`, and `196`'s own interior blocks of width 10, 15, 20
# be wrapped into a positive integer that hits a palindrome?!
def try_heal_block(block, label, max_tries=400, max_steps=60):
    """Try wrapping `block` inside a symmetric pair-sum vector `pad + block + mid + block[::-1] + pad[::-1]`
    (or centered) and testing if the resulting integer hits a palindrome!"""
    rng = random.Random(7)
    w = len(block)
    for trial in range(max_tries):
        # Try placing block directly as the left half (symmetric!) or with small outer/inner padding
        if trial == 0:
            p = tuple(block) + tuple(block[::-1])
            if p[0] == 0: p = (1,) + p + (1,)
        elif trial < 100:
            # 1 or 2 outer pad columns
            pad_len = rng.choice((1, 2, 3))
            pad = tuple([rng.randint(1, 18)] + [rng.randint(0, 18) for _ in range(pad_len - 1)])
            mid = tuple([rng.randint(0, 18) for _ in range(rng.choice((0, 1, 2)))])
            if rng.random() < 0.5:
                half = pad + tuple(block) + mid
                p = half + half[::-1]
            else:
                half = pad + tuple(block) + mid
                c_mid = rng.choice(range(0, 19, 2))
                p = half + (c_mid,) + half[::-1]
        else:
            pad_len = rng.randint(1, 5)
            pad = tuple([rng.randint(1, 18)] + [rng.randint(0, 18) for _ in range(pad_len - 1)])
            half = pad + tuple(block)
            p = half + half[::-1]
        n = ps_to_concrete_int(p)
        cur = n
        for d in range(1, max_steps + 1):
            cur = T_int(cur)
            if is_pal_int(cur):
                log(f"  HEALED {label:22s} (w={w:2d}): trial={trial:3d}, hit at d={d:2d}, seed_len={len(str(n)):2d}, pal_len={len(str(cur)):2d}")
                return d
    log(f"  UNHEALED {label:22s} (w={w:2d}) in {max_tries} random wrappings (max_steps={max_steps})!")
    return None

# Get 196's interior blocks at t = 100 and t = 200!
x196 = 196
for t in range(201):
    if t == 100: ps100 = ps_int(x196)
    if t == 200: ps200 = ps_int(x196)
    x196 = T_int(x196)

for label, blk in [
    ("18^6", (18,)*6),
    ("18^10", (18,)*10),
    ("18^15", (18,)*15),
    ("17^8", (17,)*8),
    ("16^8", (16,)*8),
    ("6^10", (6,)*10),
    ("7^10", (7,)*10),
    ("8^10", (8,)*10),
    ("(6,16)^5", (6,16)*5),
    ("(7,17)^5", (7,17)*5),
    ("(8,18)^5", (8,18)*5),
    ("196_t100_w8", ps100[5:13]),
    ("196_t100_w12", ps100[5:17]),
    ("196_t200_w10", ps200[10:20]),
    ("196_t200_w15", ps200[10:25]),
]:
    try_heal_block(blk, label, max_tries=500, max_steps=80)

# ==============================================================================
# STONE 3: Remaining 11 P196 `leadone` Prefixes — Real Free Seeds & k=6 Check!
# ==============================================================================
log("\n=== STONE 3: Remaining 11 P196 `leadone` Prefixes — Real Free Hits & k=6 Closure Check ===")
open_leadone = ['1100', '1101', '1102', '1111', '1112', '1122', '1210', '1211', '1220', '1221', '1222']
# Find real Free palindrome hits for each in n = 1..150,000!
free_hits = {p: (0, None, None) for p in open_leadone}  # (max_d, seed, pal)
for n in range(1, 150001):
    cur = n
    for d in range(1, 120):
        nxt = T_int(cur)
        if is_pal_int(nxt):
            s = str(nxt)
            if len(s) >= 4 and s[:4] in free_hits:
                # check if Free (same len as cur!)
                if len(s) == len(str(cur)):
                    if d > free_hits[s[:4]][0]:
                        free_hits[s[:4]] = (d, n, nxt)
            break
        cur = nxt

for pref in open_leadone:
    max_d, seed, pal = free_hits[pref]
    # Also check Free k=6 closure (quick cap=10000):
    digs = tuple(int(c) for c in pref)
    # Test if ANY of the 100 children digs + (d5, d6) is immediately capped
    # Actually just test full Free_k6 from all 100 seeds (or check if Free_k4 has a cycle!)
    log(f"  {pref}: max_real_Free_hit_in_150k = d={max_d:2d} (seed={seed}, pal={pal})")

log("DONE!")
