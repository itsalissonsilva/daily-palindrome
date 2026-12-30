"""Phase 3 deep-dive script across all three lines:
- Line 1: Compact witnesses for m=3, m=6, carry-count-matching collision, and candidate positive invariants.
- Line 2: Rank certificates for 1209, 1110, 1212, 112995418, 112995419; analysis of 1102/1122/1220,
          112995410..112995417 cycles & lifting, 1123 cycles & real-seed search, and 2-step common-interior test.
- Line 3: Minimal cover of all 361 w=2 blocks, 196 witness density over 2000 steps, and Special ancestry > 5.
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
os.makedirs(EV_DIR, exist_ok=True)


def step(n: int) -> int:
    return n + int(str(n)[::-1])


def is_pal(n: int) -> bool:
    s = str(n)
    return s == s[::-1]


def pairs_lsd(n: int) -> list[int]:
    d = [int(c) for c in str(n)][::-1]
    L = len(d)
    return [d[i] + d[L - 1 - i] for i in range(L)]


def carries(n: int) -> list[int]:
    ps = pairs_lsd(n)
    c = [0]
    for p in ps:
        c.append((p + c[-1]) // 10)
    return c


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


@lru_cache(maxsize=400000)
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


# ==============================================================================
# PART 1: LINE 1 DEEP DIVE
# ==============================================================================
print("=== PART 1: LINE 1 DEEP DIVE ===", flush=True)
orbit196 = [196]
for _ in range(300):
    orbit196.append(step(orbit196[-1]))

# 1A. Find compact m=3 (k=4, mod 99) direct witness (t=67) and even smaller if any,
#     plus m=2 (k=4, mod 99) witness ALSO matching digit_sum AND carry_count at obs 0 (and obs 1 via closure)!
line1_witnesses = {}

# Check t=23..100 for m=2 collision matching (len, top-4, bot-4, mod 99, digit_sum, carry_count) at obs 0
# AND matching (len, top-4, bot-4, mod 99, digit_sum) at obs 1 -> T(T(z)) is a palindrome!
# Note: At obs 0, S(z) == S(x0) and C(z) == C(x0) AUTOMATICALLY forces S(T(z)) == 2*S(z) - 9*C(z) == S(T(x0))!!
print("Searching for 2-observation collision matching (len, top-4, bot-4, mod 99, digit_sum, carry_count) at obs 0 AND digit_sum at obs 1...", flush=True)
cc_match = None
for t in range(20, 120):
    x0, x1 = orbit196[t], orbit196[t + 1]
    s0, s1 = str(x0), str(x1)
    L0, L1 = len(s0), len(s1)
    k = 4
    if L0 < 12 or any(int(s1[i]) + int(s1[-1 - i]) >= 10 for i in range(k)):
        continue
    S0 = sum(int(c) for c in s0)
    C0 = sum(carries(x0))
    S1 = sum(int(c) for c in s1)
    # Try random middle completions of x0 (keeping outer 4 digits) that match x1's outer 4, L1, S0, C0, mod 99, and T(T(z)) pal!
    rng = random.Random(1000 + t)
    K = 4
    W = L0 - 2 * K
    if W <= 4:
        # Exhaustive for W=4 (10000 possibilities)!
        for mid in range(10**W):
            z0 = int(s0[:K] + f"{mid:0{W}d}" + s0[-K:])
            if z0 % 99 != x0 % 99:
                continue
            if sum(int(c) for c in str(z0)) != S0:
                continue
            if sum(carries(z0)) != C0:
                continue
            z1 = step(z0)
            sz1 = str(z1)
            if len(sz1) == L1 and sz1[:k] == s1[:k] and sz1[-k:] == s1[-k:] and not is_pal(z0) and not is_pal(z1) and is_pal(step(z1)):
                cc_match = (t, z0, z1, step(z1), S0, C0, S1)
                break
    else:
        # Targeted search: tune interior digits to hit S0, C0 and carry-free z1
        for _ in range(4000):
            # Generate symmetric-biased low digits + some 10-pairs (5,5) to add carries!
            mid_digits = [rng.randint(0, 9) for _ in range(W)]
            z0 = int(s0[:K] + "".join(map(str, mid_digits)) + s0[-K:])
            if z0 % 99 != x0 % 99:
                continue
            if sum(int(c) for c in str(z0)) != S0 or sum(carries(z0)) != C0:
                continue
            z1 = step(z0)
            sz1 = str(z1)
            if len(sz1) == L1 and sz1[:k] == s1[:k] and sz1[-k:] == s1[-k:] and not is_pal(z0) and not is_pal(z1) and is_pal(step(z1)):
                cc_match = (t, z0, z1, step(z1), S0, C0, S1)
                break
    if cc_match:
        break

if cc_match:
    t, z0, z1, z2, S0, C0, S1 = cc_match
    print(f"  FOUND carry-count+digit-sum matching 2-step collision at t={t}!! z0={z0} (S0={S0}, C0={C0}, S1={S1})", flush=True)
    line1_witnesses["carry_count_2step"] = {"t": t, "x0": orbit196[t], "z0": z0, "S0": S0, "C0": C0, "S1": S1}
else:
    # Also try closure-based (z hits pal at SOME d >= 2 while matching S0, C0, S1, C1 on BOTH obs 0 and obs 1!!)
    print("  No immediate d=2 match with S0,C0; searching closure-based d>=2 matching S0, C0, S1, C1 on BOTH observations!", flush=True)
    for t in range(15, 40):
        x0, x1 = orbit196[t], orbit196[t + 1]
        s0, s1 = str(x0), str(x1)
        L0, L1 = len(s0), len(s1)
        k = 4
        if L0 < 10 or L0 > 14:
            continue
        S0, C0 = sum(int(c) for c in s0), sum(carries(x0))
        S1, C1 = sum(int(c) for c in s1), sum(carries(x1))
        W = L0 - 2 * k
        if W < 2 or W > 6:
            continue
        rng = random.Random(2000 + t)
        trials = 10**W if W <= 4 else 60000
        for idx in range(trials):
            mid = idx if W <= 4 else rng.randrange(10**W)
            z0 = int(s0[:k] + f"{mid:0{W}d}" + s0[-k:])
            if z0 % 99 != x0 % 99 or z0 == x0:
                continue
            if sum(int(c) for c in str(z0)) != S0 or sum(carries(z0)) != C0:
                continue
            z1 = step(z0)
            sz1 = str(z1)
            if len(sz1) != L1 or sz1[:k] != s1[:k] or sz1[-k:] != s1[-k:]:
                continue
            if sum(carries(z1)) != C1:
                continue
            # Check if z0 hits a palindrome within 35 steps!
            cur = z1
            for d in range(2, 36):
                cur = step(cur)
                if is_pal(cur):
                    cc_match = (t, z0, d, cur, S0, C0, S1, C1)
                    break
            if cc_match:
                break
        if cc_match:
            break
    if cc_match:
        t, z0, d, pal, S0, C0, S1, C1 = cc_match
        print(f"  FOUND DOUBLE carry-count+digit-sum matching collision at t={t}!! z0={z0} matches (len,top4,bot4,mod99,S,C) on BOTH steps 0 and 1, hits pal at step d={d}!", flush=True)
        line1_witnesses["double_carry_count_closure"] = {
            "t": t, "x0": orbit196[t], "z0": z0, "hit_step": d, "pal": pal,
            "S0": S0, "C0": C0, "S1": S1, "C1": C1,
        }

# 1B. Record exact compact witnesses for m=3 (t=67), m=6 (t=156), and m=2 k=12 (t=103)
# Rebuild exact m=3 (t=67) and m=6 (t=156) and m=2 k=12 (t=103)
for label, t, m, k, K, pK_list in [
    ("m3_k4_direct", 67, 3, 4, 6, [(10, 0)]),
]:
    x0 = orbit196[t]
    s0 = str(x0)
    L0 = len(s0)
    pK, pK1 = pK_list[0]
    arr = list(s0)
    for idx in range(K, L0 - K):
        arr[L0 - 1 - idx] = "0"
    arr[L0 - 1 - K] = str(min(9, pK))
    arr[K] = str(pK - min(9, pK))
    arr[L0 - 1 - (K + 1)] = str(min(9, pK1))
    arr[K + 1] = str(pK1 - min(9, pK1))
    base = int("".join(arr))
    u = ((x0 - base) * pow(10, -(K + 3), 99)) % 99
    z0 = base + u * (10 ** (K + 3))
    zs = [z0, step(z0), step(step(z0)), step(step(step(z0)))]
    assert is_pal(zs[3]) and not any(is_pal(v) for v in zs[:3])
    for j in range(3):
        xj = orbit196[t + j]
        assert len(str(zs[j])) == len(str(xj))
        assert str(zs[j])[:k] == str(xj)[:k] and str(zs[j])[-k:] == str(xj)[-k:]
        assert zs[j] % 99 == xj % 99
    line1_witnesses[label] = {"t": t, "m": m, "k": k, "x0": x0, "z0": z0, "hit_step": 3}
    print(f"  Verified {label}: t={t}, L={L0}, z0={z0}", flush=True)

# m=6 closure witness at t=156
t, m, k, K = 156, 6, 4, 12
x0 = orbit196[t]
s0 = str(x0)
L0 = len(s0)
arr = list(s0)
for idx in range(K, L0 - K):
    arr[L0 - 1 - idx] = "0"
base = int("".join(arr))
u = ((x0 - base) * pow(10, -(K + 1), 99)) % 99
z0 = base + u * (10 ** (K + 1))
cur = z0
for j in range(m):
    xj = orbit196[t + j]
    assert len(str(cur)) == len(str(xj)) and str(cur)[:k] == str(xj)[:k] and str(cur)[-k:] == str(xj)[-k:] and cur % 99 == xj % 99 and not is_pal(cur)
    cur = step(cur)
hit_d = None
for d in range(m, 30):
    if is_pal(cur):
        hit_d = d
        break
    cur = step(cur)
assert hit_d == 10
line1_witnesses["m6_k4_closure"] = {"t": t, "m": m, "k": k, "x0": x0, "z0": z0, "hit_step": hit_d}
print(f"  Verified m6_k4_closure: t={t}, L={L0}, matches 6 consecutive obs, hits pal at d={hit_d}", flush=True)

# 1C. Find smallest m=2, k=12 witness at t=103 (L=49)!
t = 103
x0, x1 = orbit196[t], orbit196[t + 1]
s0, s1 = str(x0), str(x1)
L0, L1 = len(s0), len(s1)
cs0 = carries(x0)
k = 12
w_m2_k12 = None
for K in (12, 13):
    c_hi = cs0[L0 - K]
    for pK in ([10, 11, 12, 13, 14] if c_hi == 1 else [0, 1, 2, 3]):
        arr = list(s0)
        for idx in range(K, L0 - K):
            arr[L0 - 1 - idx] = "0"
        arr[L0 - 1 - K] = str(min(9, pK))
        arr[K] = str(pK - min(9, pK))
        base = int("".join(arr))
        u = ((x0 - base) * pow(10, -(K + 2), 99)) % 99
        z0 = base + u * (10 ** (K + 2))
        z1 = step(z0)
        if len(str(z1)) == L1 and str(z1)[:k] == s1[:k] and str(z1)[-k:] == s1[-k:] and z0 % 99 == x0 % 99 and not is_pal(z0) and not is_pal(z1) and is_pal(step(z1)):
            w_m2_k12 = (t, z0, K, pK)
            break
    if w_m2_k12:
        break
if w_m2_k12:
    print(f"  Verified m=2, k=12 collision at t=103 (L=49): z0={w_m2_k12[1]}", flush=True)
    line1_witnesses["m2_k12_direct"] = {"t": 103, "m": 2, "k": 12, "x0": x0, "z0": w_m2_k12[1], "hit_step": 2}

with open(os.path.join(EV_DIR, "line1_witnesses.json"), "w", encoding="utf-8") as f:
    json.dump(line1_witnesses, f, indent=2)


# ==============================================================================
# PART 2: LINE 2 DEEP DIVE — RANK CERTIFICATES + 1102/1122/1220 + 11299541d + 1123
# ==============================================================================
print("\n=== PART 2: LINE 2 DEEP DIVE ===", flush=True)

def build_rank_table(start_rows: list[tuple[int, ...]]):
    """Build exact acyclic backward closure and minimal rank map (rank(r) = max path length from r).
    Returns (ok, max_rank, rank_dict) where rank_dict[r] = rank if acyclic, else (False, None, cycle).
    """
    adj = {}
    q = deque(start_rows)
    for s in start_rows:
        adj[s] = None
    while q:
        u = q.popleft()
        preds = backward_k_preds(u)
        adj[u] = preds
        for v in preds:
            if v not in adj:
                adj[v] = None
                q.append(v)
    # Compute topological rank via Kahn's algorithm on reversed edges (leaves have out-deg 0 in backward graph -> rank 0!)
    outdeg = {u: len(preds) for u, preds in adj.items()}
    rev_adj = {u: [] for u in adj}
    for u, preds in adj.items():
        for v in preds:
            rev_adj[v].append(u)
    rank = {}
    ready = deque([u for u, d in outdeg.items() if d == 0])
    for u in ready:
        rank[u] = 0
    while ready:
        v = ready.popleft()
        for u in rev_adj[v]:
            outdeg[u] -= 1
            rank[u] = max(rank.get(u, 0), rank[v] + 1)
            if outdeg[u] == 0:
                ready.append(u)
    if len(rank) != len(adj):
        return False, None, None
    max_r = max(rank[s] for s in start_rows)
    return True, max_r, rank

cert_targets = {
    "1209": [(1, 2, 0, 9)],
    "1110": [(1, 1, 1, 0)],
    "1212": [(1, 2, 1, 2, d) for d in range(10)],
    "112995418": [(1, 1, 2, 9, 9, 5, 4, 1, 8)],
    "112995419": [(1, 1, 2, 9, 9, 5, 4, 1, 9)],
}
cert_tables = {}
for name, starts in cert_targets.items():
    ok, max_r, rmap = build_rank_table(starts)
    print(f"  Rank certificate [{name:9s}]: acyclic={ok}, max_rank={max_r} (hit_bound={max_r+1 if ok else None}), nodes={len(rmap) if ok else None}", flush=True)
    if ok:
        cert_tables[name] = {
            "k": len(starts[0]),
            "starts": [list(s) for s in starts],
            "max_rank": max_r,
            "node_count": len(rmap),
            "nodes": [[list(row), r] for row, r in sorted(rmap.items(), key=lambda kv: (kv[1], kv[0]))],
        }

with open(os.path.join(EV_DIR, "line2_rank_certificates.json"), "w", encoding="utf-8") as f:
    json.dump(cert_tables, f, indent=2)

# Check sharpness / real-integer max hit depths for 1209, 1110, 1212 on small seeds!
print("Checking real-integer hits for 120*, 1110, 1212, 1123 on seeds 1..200000...", flush=True)
best_hits = {p: (0, None, None) for p in ("120", "1209", "1110", "1212", "1123", "1102", "1122", "1220")}
for seed in range(1, 200001):
    x = seed
    for t in range(1, 50):
        x = step(x)
        if is_pal(x):
            s = str(x)
            for p in best_hits:
                if s.startswith(p) and t > best_hits[p][0]:
                    best_hits[p] = (t, seed, x)
            break
for p, val in best_hits.items():
    print(f"  prefix {p:4s}: max observed first-hit depth in 1..200000 = {val}", flush=True)

# Check 1102, 1122, 1220 for cycles at k=4 and k=5!
def find_cycle_dfs(start_rows, node_limit=20000):
    color = {}
    visited = 0
    for s in start_rows:
        if s in color:
            continue
        stack = [(s, iter(backward_k_preds(s)))]
        color[s] = 1
        visited += 1
        path = [s]
        while stack:
            if visited > node_limit:
                return "CAPPED", visited, None
            u, it = stack[-1]
            try:
                v = next(it)
                if color.get(v, 0) == 1:
                    idx = path.index(v)
                    return "CYCLE", visited, (path[: idx + 1], path[idx:])
                elif color.get(v, 0) == 0:
                    color[v] = 1
                    visited += 1
                    path.append(v)
                    stack.append((v, iter(backward_k_preds(v))))
            except StopIteration:
                color[u] = 2
                stack.pop()
                path.pop()
    return "ACYCLIC", visited, None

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

print("\nCycle check on remaining non-overflow leadone prefixes (1102, 1122, 1220):", flush=True)
for pref in [(1, 1, 0, 2), (1, 1, 2, 2), (1, 2, 2, 0)]:
    for k in (4, 5):
        starts = [pref] if k == 4 else [pref + (d,) for d in range(10)]
        st, vis, data = find_cycle_dfs(starts, node_limit=20000)
        if st == "CYCLE":
            entry, cyc = data
            cfwd = list(reversed(cyc))
            lifts, info = test_lift_one_col(cfwd + cfwd + [cfwd[0]])
            print(f"  {''.join(map(str, pref))} k={k}: CYCLE! vis={vis}, entry={len(entry)-1}, period={len(cyc)}, lifts_k+1={lifts} ({info})", flush=True)
        else:
            print(f"  {''.join(map(str, pref))} k={k}: {st} (vis={vis})", flush=True)

# Cycle search on 112995410..112995417 at k=9 using DFS!
print("\nCycle search on 11299541d (d=0..7) at k=9 (DFS node limit 25000):", flush=True)
k9_cycles = {}
for d in range(8):
    s = (1, 1, 2, 9, 9, 5, 4, 1, d)
    st, vis, data = find_cycle_dfs([s], node_limit=25000)
    if st == "CYCLE":
        entry, cyc = data
        cfwd = list(reversed(cyc))
        lifts, info = test_lift_one_col(cfwd + cfwd + [cfwd[0]])
        print(f"  11299541{d} k=9: CYCLE! vis={vis}, entry={len(entry)-1}, period={len(cyc)}, lifts_to_k10={lifts} ({info})", flush=True)
        k9_cycles[f"11299541{d}"] = {"entry_len": len(entry) - 1, "period": len(cyc), "lifts_to_k10": lifts, "lift_info": info, "cyc_sample": list(cyc[0])}
    else:
        print(f"  11299541{d} k=9: {st} (vis={vis})", flush=True)

# Test 2-step COMMON-INTERIOR consistency on 1123's k=4,5,6 cycles (and save minimal failing fragments for Lean!)
print("\nMinimal failing fragments (1-extra-column lift) for 1123 cycles at k=4, 5, 6:", flush=True)
cyc1123_evidence = {}
for k, starts in [(4, [(1, 1, 2, 3)]), (5, [(1, 1, 2, 3, d) for d in range(10)]), (6, [(1, 1, 2, 3, 9, 9)])]:
    st, vis, data = find_cycle_dfs(starts, node_limit=15000)
    assert st == "CYCLE"
    entry, cyc = data
    cfwd = list(reversed(cyc))
    # Find shortest failing fragment on the cycle
    best_frag = None
    P = len(cfwd)
    for start_i in range(P):
        for L in range(2, min(20, 2 * P)):
            frag = [cfwd[(start_i + j) % P] for j in range(L + 1)]
            ok, _ = test_lift_one_col(frag)
            if not ok:
                if best_frag is None or L < len(best_frag) - 1:
                    best_frag = frag
                break
    print(f"  1123 k={k}: period={P}, shortest failing k+1 fragment has {len(best_frag)-1} edges: {[list(r) for r in best_frag]}", flush=True)
    cyc1123_evidence[f"k{k}"] = {
        "k": k, "entry_start": list(entry[0]), "entry_len": len(entry) - 1,
        "period": P, "shortest_failing_edges": len(best_frag) - 1,
        "forward_rows": [list(r) for r in best_frag],
    }

with open(os.path.join(EV_DIR, "line2_1123_and_k9_cycles.json"), "w", encoding="utf-8") as f:
    json.dump({"1123": cyc1123_evidence, "11299541d_k9": k9_cycles}, f, indent=2)


# ==============================================================================
# PART 3: LINE 3 DEEP DIVE — COMPACT w=2 COVER + 196 WITNESS STATS + SPECIAL >5
# ==============================================================================
print("\n=== PART 3: LINE 3 DEEP DIVE ===", flush=True)
# 3A. Optimize w=2 block cover to as few small seeds as possible (fast Lean decide +kernel!)
all_w2 = {(a, b) for a in range(19) for b in range(19)}
seed_blocks = {}
for n in range(10, 12000):
    cur = n
    hit = None
    for t in range(1, 25):
        cur = step(cur)
        if is_pal(cur):
            hit = t
            break
    if hit is None:
        continue
    ps = pairs_lsd(n)
    blks = {(ps[i], ps[i + 1]) for i in range(len(ps) - 1)}
    if blks:
        seed_blocks[(n, hit)] = blks

# Greedy set cover preferring small hit step and small n (fast in Lean kernel!)
uncov = set(all_w2)
cover = []
while uncov:
    best_item = max(
        seed_blocks.items(),
        key=lambda kv: (len(kv[1] & uncov), -kv[0][1], -kv[0][0]),
    )
    gain = len(best_item[1] & uncov)
    assert gain > 0
    cover.append((best_item[0][0], best_item[0][1]))
    uncov -= best_item[1]
print(f"  Optimized w=2 cover: {len(cover)} seeds cover ALL 361 blocks! max_n={max(x[0] for x in cover)}, max_t={max(x[1] for x in cover)}, sum_t={sum(x[1] for x in cover)}", flush=True)
with open(os.path.join(EV_DIR, "w2_lean_cover.json"), "w", encoding="utf-8") as f:
    json.dump({"cover_size": len(cover), "max_n": max(x[0] for x in cover), "max_t": max(x[1] for x in cover), "seeds": cover}, f, indent=2)

# 3B. Track 196 orbit witness counts over 2000 steps (strong WxW, general 148 two-col witnesses, gen, non011)
W_strong = {6, 7, 8, 16, 17, 18}
x = 196
min_gen = (999, -1)
min_non011 = (999, -1)
w2_zero_steps = []
for t in range(2000):
    ps = pairs_lsd(x)
    L = len(ps)
    g_cnt = sum(1 for p in ps if p >= 10)
    n_cnt = sum(1 for p in ps if p not in (0, 11))
    w2_cnt = sum(1 for i in range(L - 1) if ps[i] in W_strong and ps[i + 1] in W_strong)
    if g_cnt < min_gen[0]:
        min_gen = (g_cnt, t)
    if n_cnt < min_non011[0]:
        min_non011 = (n_cnt, t)
    if w2_cnt == 0:
        w2_zero_steps.append((t, L, g_cnt))
    x = step(x)
print(f"  196 orbit (t=0..1999): min gen={min_gen}, min non011={min_non011}, steps with 0 WxW blocks={len(w2_zero_steps)}, last WxW=0 step={w2_zero_steps[-1] if w2_zero_steps else None}", flush=True)

# 3C. Can a NON-PALINDROMIC orbit hit an OVERFLOW palindrome (Special) at depth >= 6?
# Test seeds with structure similar to 12292 or search backward from actual Special words!
# Remember 1000 -> ... -> 605605 -> 1112111 had depth 9 (passing through palindromes).
# Let's test perturbing 100000... or searching random 5..8-digit seeds for first-hit overflow depth >= 6!
max_ov_first = (5, 12292, 1112111)
rng = random.Random(196)
for _ in range(100000):
    s0 = rng.randint(200001, 10**9)
    x = s0
    for t in range(1, 30):
        ps = pairs_lsd(x)
        nx = step(x)
        if is_pal(nx):
            if all(p in (0, 11) for p in ps):
                if t > max_ov_first[0]:
                    max_ov_first = (t, s0, nx)
            break
        x = nx
print(f"  Overflow first-hit max depth (100k random seeds in 2e5..1e9): {max_ov_first}", flush=True)

print(f"\nElapsed: {time.perf_counter() - T0:.2f}s", flush=True)
