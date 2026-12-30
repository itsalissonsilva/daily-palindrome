"""
Exhaustive Deep Exploration:
Part 1: Complete analysis of ALL 18 P196 `leadone` prefixes (Special 2-step SFT + Free branch).
Part 2: Exact Special (overflow) palindrome hit-depth census over n=1..200,000 + famous delayed records!
        Inspect every seed with first-hit Special depth >= 4, and check if ANY long delayed hit is Special!
Part 3: 3-step Special rigidity & interior block backward reachability into SFT_x (w=2,3).
Part 4: Structural audit of 112995410..112995419 and prefix4_status.csv; why 8,9 close and 0..7 explode.
"""
from functools import lru_cache
from itertools import product
import csv
from pathlib import Path
import json
import time

t0_global = time.time()
def log(msg):
    print(f"[{time.time()-t0_global:6.2f}s] {msg}", flush=True)

def rev(n: int) -> int:
    return int(str(n)[::-1])

def T(n: int) -> int:
    return n + rev(n)

def is_pal(n: int) -> bool:
    s = str(n)
    return s == s[::-1]

def pair_sums(n: int):
    ds = [int(c) for c in str(n)[::-1]]
    L = len(ds)
    return [ds[i] + ds[L - 1 - i] for i in range(L)]

def is_special(n: int) -> bool:
    ps = pair_sums(n)
    return all(p in (0, 11) for p in ps)

def is_free(n: int) -> bool:
    ps = pair_sums(n)
    return all(p < 10 for p in ps)

@lru_cache(maxsize=None)
def backward_k_preds(target: tuple) -> tuple:
    k = len(target)
    res = set()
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
            yhi = 1 if i == 0 else (w[i - 1] + hi[k - i]) % 10
        out.append(ylo + yhi)
    return tuple(out)

def bfs_rank_status(seeds, max_nodes=12000):
    if not seeds:
        return {"status": "EMPTY", "nodes": 0, "max_rank": -1}
    visited = set(seeds)
    adj_back = {}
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
                    nxt.append(p)
                    if len(visited) >= max_nodes:
                        capped = True
                        break
            if capped:
                break
        if capped:
            break
        frontier = nxt
    if capped:
        return {"status": "CAPPED", "nodes": len(visited), "depth": d}
    # Kahn
    rev_edges = {u: [] for u in visited}
    for u, ps in adj_back.items():
        for p in ps:
            rev_edges[p].append(u)
    rem = {u: len(adj_back[u]) for u in visited}
    rank = {}
    q = [u for u in visited if rem[u] == 0]
    for u in q:
        rank[u] = 0
    idx = 0
    while idx < len(q):
        u = q[idx]; idx += 1
        for v in rev_edges[u]:
            rem[v] -= 1
            if rem[v] == 0:
                rank[v] = max((rank[p] for p in adj_back[v]), default=-1) + 1
                q.append(v)
    cyclic = [u for u in visited if u not in rank]
    if not cyclic:
        return {"status": "ACYCLIC", "nodes": len(visited), "max_rank": max(rank[s] for s in seeds)}
    return {"status": "CYCLIC", "nodes": len(visited), "cyclic_nodes": len(cyclic)}

# ==============================================================================
# PART 1: Complete Analysis of ALL 18 P196 `leadone` prefixes
# ==============================================================================
log("=== PART 1: ALL 18 P196 `leadone` Prefixes (Special 2-step + Free branch) ===")
SFT_MAP = {
    (0, 0, 0): 0, (0, 0, 1): 5, (1, 0, 0): 5,
    (0, 1, 0): 10, (0, 1, 1): 15, (1, 1, 0): 15, (1, 1, 1): 9,
}

def gen_special_x_prefixes(k: int):
    res = set()
    def dfs(cs):
        if len(cs) == k + 2:
            res.add(tuple(SFT_MAP[(cs[i], cs[i+1], cs[i+2])] for i in range(k)))
            return
        for nxt in (0, 1):
            if len(cs) >= 2 and cs[-2] == 1 and cs[-1] == 0 and nxt == 1:
                continue
            cs.append(nxt); dfs(cs); cs.pop()
    dfs([0, 0, 1])
    return sorted(res)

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

# Read all 18 leadone prefixes from prefix4_status.csv
csv_path = Path(__file__).resolve().parents[1] / "evidence" / "external" / "prefix4_status.csv"
leadone_list = []
status_counts = {}
with open(csv_path, newline="") as f:
    for row in csv.DictReader(f):
        st = row["status"]
        status_counts[st] = status_counts.get(st, 0) + 1
        if st == "leadone":
            leadone_list.append(row["prefix"])
log(f"prefix4_status.csv counts: {status_counts}")
log(f"18 leadone prefixes: {leadone_list}")

sft4 = gen_special_x_prefixes(4)
leadone_results = {}
for pref in leadone_list:
    digs = tuple(int(c) for c in pref)
    # 1. Special branch (k=4, 2-step SFT)
    if pref not in OV4_MAP:
        sp_info = {"1step": "IMPOSSIBLE", "2step": "IMPOSSIBLE"}
    else:
        yrow = OV4_MAP[pref]
        x_seeds = [xr for xr in sft4 if any(project_row(xr, u) == yrow for u in (0, 1))]
        if not x_seeds:
            sp_info = {"1step": "POSSIBLE", "2step": "IMPOSSIBLE (0 SFT_x seeds!)"}
        else:
            st4 = bfs_rank_status(x_seeds, max_nodes=8000)
            # Also try k=5 extension of Special branch for this prefix!
            sft5 = gen_special_x_prefixes(5)
            y5s = [yrow + (0,), yrow + (11,)]
            x5_seeds = [xr for xr in sft5 if any(project_row(xr, u) in y5s for u in (0, 1))]
            st5 = bfs_rank_status(x5_seeds, max_nodes=8000)
            sp_info = {"1step": "POSSIBLE", "x4_seeds": x_seeds, "k4": st4, "k5": st5}
    # 2. Free branch (k=4, and k=5 if needed)
    fr4 = bfs_rank_status([digs], max_nodes=8000)
    fr5 = None
    if fr4["status"] != "ACYCLIC":
        seeds5 = [digs + (d,) for d in range(10)]
        fr5 = bfs_rank_status(seeds5, max_nodes=8000)
    leadone_results[pref] = {"special": sp_info, "free_k4": fr4, "free_k5": fr5}
    log(f"  {pref}: SPECIAL={sp_info.get('2step', sp_info.get('k4'))} | FREE_k4={fr4} | FREE_k5={fr5}")

# ==============================================================================
# PART 2: Exhaustive Special (Overflow) Palindrome Census (n=1..200,000 + delayed records)
# ==============================================================================
log("\n=== PART 2: Special (Overflow) vs Free First-Hit Depth Census (1..200,000) ===")
max_free_d = (0, 0, 0)
max_spec_d = (0, 0, 0)
spec_depth_hist = {}
deep_spec_examples = []  # (d, n, pal)

for n in range(1, 200001):
    cur = n
    hit = False
    for d in range(1, 200):
        nxt = T(cur)
        if is_pal(nxt):
            spec = is_special(cur)
            if spec:
                spec_depth_hist[d] = spec_depth_hist.get(d, 0) + 1
                if d > max_spec_d[0]:
                    max_spec_d = (d, n, nxt)
                if d >= 5:
                    deep_spec_examples.append((d, n, nxt))
            else:
                if d > max_free_d[0]:
                    max_free_d = (d, n, nxt)
            hit = True
            break
        cur = nxt

log(f"n=1..200,000: max FIRST-HIT Free depth = {max_free_d[0]} (n={max_free_d[1]}, pal={max_free_d[2]})")
log(f"n=1..200,000: max FIRST-HIT Special depth = {max_spec_d[0]} (n={max_spec_d[1]}, pal={max_spec_d[2]})")
log(f"Special first-hit depth histogram: {sorted(spec_depth_hist.items())}")
log(f"First-hit Special examples with d>=5 ({len(deep_spec_examples)} total), first 15:")
for d, n, pal in deep_spec_examples[:15]:
    # Print full trajectory
    traj = [n]
    c = n
    for _ in range(d):
        c = T(c); traj.append(c)
    log(f"  d={d} n={n} -> pal={pal} | traj={traj}")

# Also test famous delayed palindromes!
log("\nChecking famous delayed palindrome records for Free vs Special final step:")
delayed_records = [
    ("89 (d=24)", 89),
    ("10911 (d=55)", 10911),
    ("10677 (d=53)", 10677),
    ("1997 (d=17)", 1997),
    ("1999291987030606810 (d=261?)", 1999291987030606810),
    ("1186060307891929990 (d=261)", 1186060307891929990),
    ("1000206827388999999095750 (sample)", 1000206827388999999095750),
]
for label, seed in delayed_records:
    c = seed
    for d in range(1, 300):
        nxt = T(c)
        if is_pal(nxt):
            s_nxt = str(nxt)
            log(f"  {label}: hit at d={d}, len={len(s_nxt)}, prefix4={s_nxt[:4]}, Special={is_special(c)}, Free={is_free(c)}")
            break
        c = nxt

# ==============================================================================
# PART 3: 3-Step Special Predecessor Rigidity & Interior Block Collapse!
# ==============================================================================
log("\n=== PART 3: Exact 3-Step Special Predecessor Analysis ===")
# Check ALL w in 1..200,000 with Special(T(T(w))) (i.e. T^3(w) is Special palindrome!)
w3_all = []
w3_first = []
g_counts_all = {0: 0, 1: 0}
g_counts_first = {0: 0, 1: 0}
w3_pair_alphabet_all = set()
w3_pair_alphabet_first = set()

for w in range(1, 200001):
    x = T(w)
    y = T(x)
    if is_special(y):
        g_wx = 1 if len(str(x)) > len(str(w)) else 0
        ps_w = pair_sums(w)
        g_counts_all[g_wx] += 1
        w3_pair_alphabet_all.update(ps_w)
        w3_all.append((w, x, y, T(y), g_wx))
        if not is_pal(w) and not is_pal(x) and not is_pal(y):
            g_counts_first[g_wx] += 1
            w3_pair_alphabet_first.update(ps_w)
            w3_first.append((w, x, y, T(y), g_wx))

log(f"3-step Special in 1..200,000: total={len(w3_all)} (g={g_counts_all}), first-hit={len(w3_first)} (g={g_counts_first})")
log(f"  Pair-sum alphabet of w (all): {sorted(w3_pair_alphabet_all)}")
log(f"  Pair-sum alphabet of w (first-hit): {sorted(w3_pair_alphabet_first)}")
for w, x, y, z, g_wx in w3_first[:12]:
    log(f"  first-hit 3-step: w={w} (ps={pair_sums(w)}, g={g_wx}) -> x={x} (ps={pair_sums(x)}) -> y={y} -> z={z}")

# Also: Interior contiguous block backward reachability into SFT_x (from earlier Part 3!)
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

def gen_interior_sft_x(w):
    res = set()
    def dfs(cs):
        if len(cs) == w + 2:
            res.add(tuple(SFT_MAP[(cs[i], cs[i+1], cs[i+2])] for i in range(w)))
            return
        for nxt in (0, 1):
            if len(cs) >= 2 and cs[-2] == 1 and cs[-1] == 0 and nxt == 1:
                continue
            cs.append(nxt); dfs(cs); cs.pop()
    dfs([])
    return res

sft2 = gen_interior_sft_x(2)
sft3 = gen_interior_sft_x(3)
log(f"\nInterior SFT_x counts: w=2 -> {len(sft2)}/361, w=3 -> {len(sft3)}/6859")
all_w2 = list(product(range(19), repeat=2))
all_w3 = list(product(range(19), repeat=3))
cur2, cur3 = set(sft2), set(sft3)
for step in range(1, 6):
    nxt2 = {B for B in all_w2 if any(block_next(B, a, b, 0) in cur2 for a in (0,1) for b in (0,1))}
    nxt3 = {B for B in all_w3 if any(block_next(B, a, b, 0) in cur3 or block_next(B, a, b, 1) in cur2 for a in (0,1) for b in (0,1))}
    log(f"  Step -{step} before SFT_x (end width >= 2): w=2 has {len(nxt2)}/361, w=3 has {len(nxt3)}/6859")
    cur2, cur3 = nxt2, nxt3

# ==============================================================================
# PART 4: Why do 112995418 and 112995419 close while 112995410..7 explode?
# ==============================================================================
log("\n=== PART 4: Anatomy of 112995410..112995419 at k=9 ===")
for d9 in range(10):
    row = (1, 1, 2, 9, 9, 5, 4, 1, d9)
    p1 = backward_k_preds(row)
    p2 = set()
    for r1 in p1:
        p2.update(backward_k_preds(r1))
    p3 = set()
    for r2 in p2:
        p3.update(backward_k_preds(r2))
    p4 = set()
    for r3 in p3:
        p4.update(backward_k_preds(r3))
    p5 = set()
    for r4 in p4:
        p5.update(backward_k_preds(r4))
    log(f"  11299541{d9}: layer sizes d1={len(p1)}, d2={len(p2)}, d3={len(p3)}, d4={len(p4)}, d5={len(p5)}")

log("DONE!")
