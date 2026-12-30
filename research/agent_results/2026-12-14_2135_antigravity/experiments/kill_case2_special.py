"""
Exhaustive Exploration of Case II (Special / Overflow Palindrome) Backward Trees!

We discovered at k=4 that of the 8 valid 4-digit overflow prefixes:
- 1100, 1101, 1221: 0 SFT_x seeds (IMPOSSIBLE in 2 steps!)
- 1222: ACYCLIC in 3 nodes, max rank 2 (DEAD in 4 steps!)
- 1211: ACYCLIC in 15 nodes, max rank 6 (DEAD in 8 steps!)
- Only 1111, 1112, 1210 survive at k=4!

Now we systematically refine 1111, 1112, 1210 at k = 5, 6, 7, 8, 9, 10!
Which branches close cleanly, and WHICH exact SFT_x rows remain open (and WHY — real deep orbits or spurious doubling cycles)?
"""
from functools import lru_cache
import time

t0 = time.time()
def log(msg):
    print(f"[{time.time()-t0:6.2f}s] {msg}", flush=True)

SFT_MAP = {
    (0, 0, 0): 0, (0, 0, 1): 5, (1, 0, 0): 5,
    (0, 1, 0): 10, (0, 1, 1): 15, (1, 1, 0): 15, (1, 1, 1): 9,
}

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

def sft_children(cs_prefix):
    """Extend a 101-free carry prefix by 1 bit."""
    out = []
    for nxt in (0, 1):
        if len(cs_prefix) >= 2 and cs_prefix[-2] == 1 and cs_prefix[-1] == 0 and nxt == 1:
            continue
        out.append(cs_prefix + (nxt,))
    return out

def cs_to_xrow(cs):
    k = len(cs) - 2
    return tuple(SFT_MAP[(cs[i], cs[i+1], cs[i+2])] for i in range(k))

def cs_to_zprefix(cs):
    """Given carry sequence c_0..c_{k+1} of x->y, compute the leading k digits of z = T(y)."""
    # p_i(y) = 11 if c_i != c_{i+2} else 0
    # In y->z: carry_z[0] = 0, carry_z[i+1] = 1 if p_i(y)==11 else 0
    # z_i = carry_z[i] + carry_z[i+1]
    k = len(cs) - 2
    cz = [0] + [1 if cs[i] != cs[i+2] else 0 for i in range(k)]
    return "".join(str(cz[i] + cz[i+1]) for i in range(k))

def test_row_acyclic(row, max_nodes=8000):
    visited = {row}
    adj_back = {}
    frontier = [row]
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
        return ("CAPPED", len(visited), d)
    # Check acyclicity with Kahn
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
    if row in rank:
        return ("ACYCLIC", len(visited), rank[row])
    else:
        cyc_cnt = len(visited) - len(rank)
        return ("CYCLIC", len(visited), cyc_cnt)

# Adaptive tree-splitting search over ALL Special SFT_x branches!
# Start at k=4 with all 5 SFT carry strings of length 6:
log("=== ADAPTIVE REFINEMENT OF THE ENTIRE CASE II (SPECIAL) BRANCH (k=4..10) ===")
def gen_cs(k):
    res = [(0, 0, 1)]
    for _ in range(k - 1):
        nxt = []
        for cs in res:
            nxt.extend(sft_children(cs))
        res = nxt
    return res

active = gen_cs(4)
closed_leaves = []

for k in range(4, 11):
    log(f"\n--- Width k={k}: testing {len(active)} active SFT_x branches ---")
    next_active = []
    cap = 6000 if k <= 7 else (4000 if k <= 8 else 2500)
    for cs in active:
        xrow = cs_to_xrow(cs)
        zpref = cs_to_zprefix(cs)
        st, nodes, val = test_row_acyclic(xrow, max_nodes=cap)
        if st == "ACYCLIC":
            closed_leaves.append((k, zpref, xrow, nodes, val))
            log(f"  CLOSED  z={zpref} x={xrow} | nodes={nodes}, rank={val}")
        else:
            log(f"  OPEN    z={zpref} x={xrow} | {st} (nodes={nodes}, val={val})")
            next_active.extend(sft_children(cs))
    active = next_active
    if not active:
        log("ALL CASE II (SPECIAL) BRANCHES COMPLETELY CLOSED!!")
        break

log(f"\nSummary through k=10: {len(closed_leaves)} closed leaves, {len(active)} still open at k=11")
if active:
    log("Remaining open z-prefixes at k=10 (their k=11 children):")
    # Deduplicate their k=10 parents
    parents10 = sorted(set(cs[:-1] for cs in active))
    for cs in parents10:
        log(f"  OPEN k=10: z={cs_to_zprefix(cs)} | cs={''.join(map(str,cs))} | x={cs_to_xrow(cs)}")

# Also check the first 3 backward layers of the open k=10 survivors (or k=8 survivors)!
log("\nInspecting exact 1-step & 2-step predecessors of the 3 surviving k=4 branches:")
for cs in [(0,0,1,0,0,0), (0,0,1,0,0,1), (0,0,1,1,1,1)]:
    xrow = cs_to_xrow(cs)
    p1 = backward_k_preds(xrow)
    log(f"  z={cs_to_zprefix(cs)} x={xrow}: {len(p1)} 1-step preds = {p1}")
    for r in p1:
        p2 = backward_k_preds(r)
        log(f"    pred {r} -> {len(p2)} 2-step preds: {p2[:8]}{'...' if len(p2)>8 else ''}")
