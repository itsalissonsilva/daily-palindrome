"""
Ruthless Attack on the Case II (Special / Overflow Palindrome) Depth-9 Ceiling!

Goals:
1. Inspect full trajectories of the exotic depth-9 Special hits:
   - z = 121000121121000121 (L_y=17, u0 starts with (1, 4, 12, 10, 7, 16)!)
   - z = 11110000111211100001111 (L_y=22)
   - The (1, 0, 12, 1) branch of 11110..01111 (L_y=23)
   WHY did (1, 4, 12, 10, 7, 16, ...) stop at depth 9?! Can a longer variant break depth 9?!
2. Test parameterized generalizations of ALL depth-9 families up to L_y = 35!
3. Explicitly trace the k=4 cycle of `1210` (period 4) and `1111` (period 30) INTO `(5,15,9,9)` and `(5,10,5,0)`,
   and test multi-column lifting (k=4 -> k=5 -> k=6 -> k=7 -> k=8 -> full integer!) to see whether ANY
   cycle entry can be realized by an actual integer hitting Special at depth >= 10!
4. Also test if 112995410..112995417 actually close with a slightly larger node cap (or at k=10),
   and inspect why d9=7 vs d9=8 diverges!
"""
from functools import lru_cache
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
    # z_i = c_i + c_{i+1} with c_0 = 0, c_1 = 1, p_i(y) = 11 * c_{i+1}
    z = [int(ch) for ch in z_str]
    c = [0]
    for zi in z[:-1]:
        c.append(zi - c[-1])
    assert c[-1] == z[-1], f"bad z {z_str}: c={c}"
    return tuple(11 * ci for ci in c[1:])

def exact_first_hit_bfs(y_ps, cap=15000):
    best = (1, y_ps, [y_ps])
    parent = {y_ps: None}
    q = [(y_ps, 1)]
    idx = 0
    capped = False
    while idx < len(q):
        v, d = q[idx]; idx += 1
        for u in full_exact_preds(v, limit=2000):
            if is_pal_ps(u): continue
            if u not in parent:
                parent[u] = v
                nd = d + 1
                if nd > best[0]:
                    path = [u]; cur = v
                    while cur is not None:
                        path.append(cur); cur = parent[cur]
                    best = (nd, u, path)
                q.append((u, nd))
                if len(parent) >= cap:
                    capped = True; break
        if capped: break
    return best, len(parent), capped, parent

# ==============================================================================
# PART 1: Inspect the exotic depth-9 paths & WHY they stopped!
# ==============================================================================
log("=== PART 1: Full Trajectories of Exotic Depth-9 Special Hits ===")
for z_str in [
    "121000121121000121",
    "11110000111211100001111",
    "111211100001112111",
]:
    y_ps = z_str_to_y_ps(z_str)
    bf, nf, cap, _ = exact_first_hit_bfs(y_ps, cap=15000)
    log(f"\nz = {z_str} (L_y={len(y_ps)}): max_first_hit={bf[0]}, nodes={nf}, capped={cap}")
    for si, row in enumerate(bf[2]):
        log(f"  step {si:2d} (L={len(row):2d}): {row}")
    # Check ALL preds of step 0 (even palindromic ones!)
    u0 = bf[2][0]
    raw_p = full_exact_preds(u0)
    log(f"  raw preds of step 0 (including pal): count={len(raw_p)}, sample={raw_p[:5]}")

# ==============================================================================
# PART 2: Attack! Generalize 121000121121000121 & 11110000111211100001111 & 11110..01111 to BREAK depth 9!
# ==============================================================================
log("\n=== PART 2: Parameterized Attack on Depth-9 Ceiling (L_y up to 34) ===")
candidates = []
# Generalize 1210^a 121 0^b 121 0^a 121:
for a in range(1, 8):
    for b in range(0, 7):
        z = "121" + "0"*a + "121" + "0"*b + "121" + "0"*a + "121"
        if len(z) <= 35:
            candidates.append((f"121_a{a}_b{b}", z))
# Generalize 1111 0^a 1112 111 0^a 1111:
for a in range(0, 10):
    z = "1111" + "0"*a + "1112111" + "0"*a + "1111"
    if len(z) <= 35:
        candidates.append((f"1111_1112_a{a}", z))
# Generalize 1111 0^a 1111:
for a in range(12, 26, 2):
    z = "1111" + "0"*a + "1111"
    candidates.append((f"1111_zeros{a}", z))
# Generalize 121 0^a 121:
for a in range(14, 28, 2):
    z = "121" + "0"*a + "121"
    candidates.append((f"121_zeros{a}", z))
# Generalize 1210^a 1221 0^a 121 and 1210^a 1111 0^a 121:
for a in range(1, 8):
    candidates.append((f"121_1221_a{a}", "121" + "0"*a + "1221" + "0"*a + "121"))
    candidates.append((f"121_1111_a{a}", "121" + "0"*a + "1111" + "0"*a + "121"))
    candidates.append((f"121_1112111_a{a}", "121" + "0"*a + "1112111" + "0"*a + "121"))

best_attack = (0, None, None)
for label, z_str in candidates:
    try:
        y_ps = z_str_to_y_ps(z_str)
    except AssertionError:
        continue
    bf, nf, cap, _ = exact_first_hit_bfs(y_ps, cap=8000)
    if bf[0] >= 9:
        log(f"  [{label}] L_y={len(y_ps):2d} z={z_str}: depth={bf[0]} (nodes={nf}, cap={cap}) u0[:6]={bf[1][:6]}")
    if bf[0] > best_attack[0]:
        best_attack = (bf[0], label, (z_str, bf[2]))
        if bf[0] >= 10:
            log(f"  *** DEPTH-9 CEILING BROKEN!! depth={bf[0]} on {label} z={z_str} ***")
            for si, row in enumerate(bf[2]):
                log(f"    step {si:2d} (L={len(row):2d}): {row}")
log(f"Parameterized attack complete ({len(candidates)} targets): max depth = {best_attack[0]} ({best_attack[1]})")

# ==============================================================================
# PART 3: Trace k=4 cycles of 1210 and 1111 INTO Special, and test lifting k=4->5->6->7->8!
# ==============================================================================
log("\n=== PART 3: Lifting Test of k=4 Cycle-to-Special Entry Paths (1210 and 1111) ===")
@lru_cache(maxsize=None)
def backward_k_preds(target: tuple) -> tuple:
    k = len(target)
    res = set()
    def dfs0(i, c_in, b_out, acc):
        if i == k: res.add(tuple(acc)); return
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
        if i == k: res.add(tuple(acc)); return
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
    for i in range(k): lo[i + 1] = (w[i] + lo[i]) // 10
    hi = [u] + [0] * k
    for i in range(k): hi[i + 1] = (w[k - 1 - i] + hi[i]) // 10
    g = hi[k]
    out = []
    for i in range(k):
        ylo = (w[i] + lo[i]) % 10
        yhi = (w[i] + hi[k - 1 - i]) % 10 if g == 0 else (1 if i == 0 else (w[i - 1] + hi[k - i]) % 10)
        out.append(ylo + yhi)
    return tuple(out)

# Find the shortest backward path at k=4 from (5,15,9,9) to the period-4 cycle [(10,4,16,8), (1,5,11,15), (2,11,3,12), (5,2,8,4)]
def trace_entry_to_cycle(target_x, cyc_nodes, name):
    cyc_set = set(cyc_nodes)
    parent = {target_x: None}
    q = [target_x]
    idx = 0
    hit_node = None
    while idx < len(q) and len(parent) < 20000:
        u = q[idx]; idx += 1
        if u in cyc_set:
            hit_node = u
            break
        for p in backward_k_preds(u):
            if p not in parent:
                parent[p] = u
                q.append(p)
    if not hit_node:
        log(f"[{name}] cycle not reached in 20k nodes")
        return
    # Reconstruct forward path: hit_node -> ... -> target_x
    path = []
    cur = hit_node
    while cur is not None:
        path.append(cur)
        cur = parent[cur]
    log(f"[{name}] Entry path from cycle node {hit_node} to {target_x} has length {len(path)-1}:")
    for si, r in enumerate(path):
        log(f"    e{si:2d}: {r}")
    # Now test 1-column lifting of THIS ENTRY PATH backwards from target_x (where target_x extends to SFT_x(5)!)
    # Check ALL extensions target_x + (d5,) for d5 in (0..18) [or specifically SFT_x(5) extensions!]
    k = len(target_x)
    # Forward lifting along path starting from ALL 19 extensions of path[0]:
    states = set(path[0] + (d,) for d in range(19))
    surv = [len(states)]
    for i in range(len(path) - 1):
        nxt = set()
        for w in states:
            for u in (0, 1):
                img = project_row(w, u)
                if img[:k] == path[i+1]:
                    nxt.add(img)
        states = nxt
        surv.append(len(states))
    # Filter surviving final states to valid SFT_x(5) extensions!
    sft5_valid = {target_x + (9,), target_x + (15,)} if target_x == (5,15,9,9) else {target_x + (0,), target_x + (5,)}
    surv_sft = [w for w in states if w in sft5_valid]
    log(f"  1-col lift along entry path: surv={surv}, final states={sorted(states)}, valid SFT5={surv_sft}")

trace_entry_to_cycle((5, 15, 9, 9), [(10,4,16,8), (1,5,11,15), (2,11,3,12), (5,2,8,4)], "1210_k4_cyc4")
trace_entry_to_cycle((5, 10, 5, 0), [(11,0,11,1), (2,2,2,3), (4,4,4,6), (8,8,8,12), (16,16,17,4)], "1111_k4_cyc30")

# ==============================================================================
# PART 4: Check 112995417 vs 112995418 at k=9 with cap=20,000!
# ==============================================================================
log("\n=== PART 4: Deeper BFS on 112995410..112995417 at k=9 (cap=15,000) ===")
for d9 in [7, 6, 0]:
    row = (1, 1, 2, 9, 9, 5, 4, 1, d9)
    visited = {row}
    frontier = [row]
    layers = [1]
    capped = False
    for d in range(1, 30):
        nxt = []
        for u in frontier:
            for p in backward_k_preds(u):
                if p not in visited:
                    visited.add(p)
                    nxt.append(p)
                    if len(visited) >= 15000:
                        capped = True; break
            if capped: break
        layers.append(len(nxt))
        frontier = nxt
        if not frontier or capped:
            break
    log(f"  11299541{d9}: capped={capped}, total_nodes={len(visited)}, layers={layers}")

log("DONE!")
