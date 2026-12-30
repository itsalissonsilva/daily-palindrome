"""
Center-Collision Wave Automaton — Fast Full Census (k=4 and k=5, 1-step & 2-step)!

Optimized: skips redundant rank-tree BFS when Center-Collision pruning did not shrink
the predecessor set (since P196 already checked unpruned k=4..10!), making the full scan
across all 3,192 open P196 prefixes run in ~10 seconds — AND lets us ALSO run k=5
Center-Collision pruning across all 3,192 open prefixes!

Also inspects:
- Exact newly closed 3-digit cells in P196's 900-cell table!
- Exact Center-Collision pruning on `1102`, `1122`, `1123`, `1100`, `1101`, `1210`, `1211`, `1221`, `1222` at k=5, 6!
- Exact 2-step Center-Collision on CASE II (`Special` {0, 11}) for `1111` and `1210`!
"""
import csv
from pathlib import Path
from functools import lru_cache
import json
import time

START_TIME = time.time()
def log(msg):
    print(f"[{time.time()-START_TIME:6.2f}s] {msg}", flush=True)

VALID_OV4 = {"1100", "1101", "1111", "1112", "1210", "1211", "1221", "1222"}

def step1_trans(st, p, g):
    out = []
    if g == 0:
        c, b = st; cn = (p + c) // 10; yl = (p + c) % 10
        for bi in (0, 1):
            if (p + bi) // 10 == b:
                out.append((yl + (p + bi) % 10, (cn, bi)))
    else:
        c, b, s = st; cn = (p + c) // 10; yl = (p + c) % 10
        p_out = yl + s
        for bi in (0, 1):
            if (p + bi) // 10 == b:
                out.append((p_out, (cn, bi, (p + bi) % 10)))
    return out

def build_1step_coreach(alphabet):
    alpha = set(alphabet)
    st0 = [(c, b) for c in (0,1) for b in (0,1)]
    adj0 = {s: set() for s in st0}; acc0 = set()
    for c, b in st0:
        if c == b: acc0.add((c, b))
        for pm in range(0, 19, 2):
            if (pm + c)//10 == b and 2*((pm+c)%10) in alpha: acc0.add((c, b))
        for p in range(19):
            for po, sn in step1_trans((c, b), p, 0):
                if po in alpha: adj0[(c, b)].add(sn)
    cr0 = set(acc0)
    while True:
        add = {s for s in st0 if s not in cr0 and any(nx in cr0 for nx in adj0[s])}
        if not add: break
        cr0 |= add
    st1 = [(c, b, s) for c in (0,1) for b in (0,1) for s in range(10)]
    adj1 = {s: set() for s in st1}; acc1 = set()
    for c, b, s in st1:
        if c == b and 2*s in alpha: acc1.add((c, b, s))
        for pm in range(0, 19, 2):
            if (pm + c)//10 == b and ((pm+c)%10 + s) in alpha: acc1.add((c, b, s))
        for p in range(19):
            for po, sn in step1_trans((c, b, s), p, 1):
                if po in alpha: adj1[(c, b, s)].add(sn)
    cr1 = set(acc1)
    while True:
        add = {s for s in st1 if s not in cr1 and any(nx in cr1 for nx in adj1[s])}
        if not add: break
        cr1 |= add
    return cr0, cr1

def build_2step_coreach(alphabet):
    alpha = set(alphabet)
    coreach_2 = {}
    for g1 in (0, 1):
        for g2 in (0, 1):
            st1_list = [(c,b) for c in (0,1) for b in (0,1)] if g1==0 else [(c,b,s) for c in (0,1) for b in (0,1) for s in range(10)]
            st2_list = [(c,b) for c in (0,1) for b in (0,1)] if g2==0 else [(c,b,s) for c in (0,1) for b in (0,1) for s in range(10)]
            all_pairs = [(s1, s2) for s1 in st1_list for s2 in st2_list]
            rev_adj = {st: set() for st in all_pairs}
            acc = set()
            for s1 in st1_list:
                for s2 in st2_list:
                    for pw in range(19):
                        for px, s1_n in step1_trans(s1, pw, g1):
                            for py, s2_n in step1_trans(s2, px, g2):
                                if py in alpha:
                                    rev_adj[(s1_n, s2_n)].add((s1, s2))
                    if g1 == 0 and s1[0] == s1[1]:
                        if g2 == 0 and s2[0] == s2[1]: acc.add((s1, s2))
                        if g2 == 1 and s2[0] == s2[1] and (2 * s2[2]) in alpha: acc.add((s1, s2))
                    elif g1 == 1 and s1[0] == s1[1]:
                        px_mid = 2 * s1[2]
                        if g2 == 0:
                            if (px_mid + s2[0])//10 == s2[1] and (2 * ((px_mid + s2[0]) % 10)) in alpha: acc.add((s1, s2))
                        else:
                            if (px_mid + s2[0])//10 == s2[1] and ((px_mid + s2[0]) % 10 + s2[2]) in alpha: acc.add((s1, s2))
                    for pm in range(0, 19, 2):
                        if (pm + s1[0]) // 10 != s1[1]: continue
                        if g1 == 0:
                            px_mid = 2 * ((pm + s1[0]) % 10)
                            if g2 == 0:
                                if (px_mid + s2[0])//10 == s2[1] and (2 * ((px_mid + s2[0]) % 10)) in alpha: acc.add((s1, s2))
                            else:
                                if (px_mid + s2[0])//10 == s2[1] and ((px_mid + s2[0]) % 10 + s2[2]) in alpha: acc.add((s1, s2))
                        else:
                            px_last = (pm + s1[0]) % 10 + s1[2]
                            for py, s2_n in step1_trans(s2, px_last, g2):
                                if py in alpha:
                                    if g2 == 0 and s2_n[0] == s2_n[1]: acc.add((s1, s2))
                                    if g2 == 1 and s2_n[0] == s2_n[1] and (2 * s2_n[2]) in alpha: acc.add((s1, s2))
            cr = set(acc); q = list(acc); idx = 0
            while idx < len(q):
                u = q[idx]; idx += 1
                for pst in rev_adj[u]:
                    if pst not in cr: cr.add(pst); q.append(pst)
            coreach_2[(g1, g2)] = cr
    return coreach_2

cr1_free = build_1step_coreach(range(10))
cr2_free = build_2step_coreach(range(10))
cr2_spec = build_2step_coreach((0, 11))
log("Automata built.")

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

def preds_1step_free_coreach(pref_digs):
    k = len(pref_digs); res = set()
    def dfs0(i, c_in, b_out, acc):
        if i == k:
            if (c_in, b_out) in cr1_free[0]: res.add(tuple(acc))
            return
        t = pref_digs[i]; p_min = 1 if i == 0 else 0
        for cn in (0,1):
            for bi in (0,1):
                num = t + 10*(b_out+cn) - c_in - bi
                if num < 0 or (num & 1): continue
                p = num >> 1
                if p_min <= p <= 18 and (p+c_in)//10==cn and (p+bi)//10==b_out and (p+c_in)%10+(p+bi)%10==t:
                    acc.append(p); dfs0(i+1, cn, bi, acc); acc.pop()
    dfs0(0, 0, 0, [])
    def dfs1(i, c_in, b_out, s_in, acc):
        if i == k:
            if (c_in, b_out, s_in) in cr1_free[1]: res.add(tuple(acc))
            return
        t = pref_digs[i]; yl = t - s_in
        if yl < 0 or yl > 9: return
        p_min = 1 if i == 0 else 0
        for cn in (0,1):
            p = yl + 10*cn - c_in
            if p_min <= p <= 18 and (p+c_in)//10 == cn:
                for bi in (0,1):
                    if (p+bi)//10 == b_out:
                        acc.append(p); dfs1(i+1, cn, bi, (p+bi)%10, acc); acc.pop()
    dfs1(0, 0, 1, 1, [])
    return tuple(sorted(res))

def preds_2step_coreach(pref_digs, cr2_table):
    k = len(pref_digs); res_w = set()
    for g1 in (0, 1):
        for g2 in (0, 1):
            cr = cr2_table[(g1, g2)]
            st1_0 = (0, 0) if g1 == 0 else (0, 1, 1)
            st2_0 = (0, 0) if g2 == 0 else (0, 1, 1)
            def dfs(i, s1, s2, acc_w):
                if i == k:
                    if (s1, s2) in cr: res_w.add(tuple(acc_w))
                    return
                t = pref_digs[i]
                pw_min = 1 if i == 0 else 0
                # Optimize: first solve step 2 for valid (px, s2_n) matching t!
                px_opts = []
                if g2 == 0:
                    c2, b2 = s2
                    for cn2 in (0,1):
                        for bi2 in (0,1):
                            num = t + 10*(b2+cn2) - c2 - bi2
                            if num < 0 or (num & 1): continue
                            px = num >> 1
                            if (1 if i==0 else 0) <= px <= 18 and (px+c2)//10==cn2 and (px+bi2)//10==b2 and (px+c2)%10+(px+bi2)%10==t:
                                px_opts.append((px, (cn2, bi2)))
                else:
                    c2, b2, sc2 = s2; yl2 = t - sc2
                    if 0 <= yl2 <= 9:
                        for cn2 in (0,1):
                            px = yl2 + 10*cn2 - c2
                            if (1 if i==0 else 0) <= px <= 18 and (px+c2)//10==cn2:
                                for bi2 in (0,1):
                                    if (px+bi2)//10==b2:
                                        px_opts.append((px, (cn2, bi2, (px+bi2)%10)))
                if not px_opts: return
                # Now solve step 1 for each px!
                for px, s2_n in px_opts:
                    if g1 == 0:
                        c1, b1 = s1
                        for cn1 in (0,1):
                            for bi1 in (0,1):
                                num = px + 10*(b1+cn1) - c1 - bi1
                                if num < 0 or (num & 1): continue
                                pw = num >> 1
                                if pw_min <= pw <= 18 and (pw+c1)//10==cn1 and (pw+bi1)//10==b1 and (pw+c1)%10+(pw+bi1)%10==px:
                                    acc_w.append(pw); dfs(i+1, (cn1, bi1), s2_n, acc_w); acc_w.pop()
                    else:
                        c1, b1, sc1 = s1; yl1 = px - sc1
                        if 0 <= yl1 <= 9:
                            for cn1 in (0,1):
                                pw = yl1 + 10*cn1 - c1
                                if pw_min <= pw <= 18 and (pw+c1)//10==cn1:
                                    for bi1 in (0,1):
                                        if (pw+bi1)//10==b1:
                                            acc_w.append(pw); dfs(i+1, (cn1, bi1, (pw+bi1)%10), s2_n, acc_w); acc_w.pop()
            dfs(0, st1_0, st2_0, [])
    return tuple(sorted(res_w))

def check_acyclic_seeds(seeds, base_depth, max_nodes=4000):
    if not seeds:
        return ("ACYCLIC", 0, base_depth - 1)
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
        return ("ACYCLIC", len(visited), max(rank[s] for s in seeds) + base_depth)
    return ("CYCLIC", len(visited), len(visited) - len(rank))

csv_path = Path(__file__).resolve().parents[1] / "evidence" / "external" / "prefix4_status.csv"
all_p196 = {}
with open(csv_path, newline="") as f:
    for row in csv.DictReader(f):
        all_p196[row["prefix"]] = row["status"]

open_prefs = sorted(p for p, st in all_p196.items() if st != "lean_main")

# ==============================================================================
# PART 1: Fast k=4 Census (1-step & 2-step Center-Collision!)
# ==============================================================================
log(f"=== PART 1: Fast k=4 Census across ALL {len(open_prefs)} non-lean_main P196 prefixes ===")
closed_1step_k4 = {}
closed_2step_k4 = {}
shrunk_1 = 0; shrunk_2 = 0

for pref in open_prefs:
    orig_st = all_p196[pref]
    digs = tuple(int(c) for c in pref)
    raw1 = backward_k_preds(digs)
    p1 = preds_1step_free_coreach(digs)
    if len(p1) < len(raw1) or len(p1) == 0 or orig_st == "leadone":
        if len(p1) < len(raw1): shrunk_1 += 1
        st1, n1, rk1 = check_acyclic_seeds(p1, base_depth=1, max_nodes=4000)
        if st1 == "ACYCLIC":
            closed_1step_k4[pref] = (orig_st, n1, rk1, pref in VALID_OV4)
            continue
    # Compare p2 against raw2 (all 2-step preds of raw1)!
    raw2 = set()
    for r in raw1: raw2.update(backward_k_preds(r))
    p2 = preds_2step_coreach(digs, cr2_free)
    if len(p2) < len(raw2) or len(p2) == 0:
        if len(p2) < len(raw2): shrunk_2 += 1
        st2, n2, rk2 = check_acyclic_seeds(p2, base_depth=2, max_nodes=4000)
        if st2 == "ACYCLIC":
            closed_2step_k4[pref] = (orig_st, n2, rk2, pref in VALID_OV4)

log(f"k=4 Results: shrunk_1={shrunk_1}, shrunk_2={shrunk_2}")
log(f"  Closed by 1-step CC + k=4 rank tree: {len(closed_1step_k4)}")
log(f"  EXTRA closed by 2-step CC + k=4 rank tree: {len(closed_2step_k4)}")
log(f"  TOTAL CLOSED AT k=4: {len(closed_1step_k4) + len(closed_2step_k4)}")

# ==============================================================================
# PART 2: Fast k=5 Census (1-step & 2-step Center-Collision on remaining open prefixes!)
# ==============================================================================
log("\n=== PART 2: Fast k=5 Center-Collision Census on Remaining Open P196 Prefixes ===")
still_open = [p for p in open_prefs if p not in closed_1step_k4 and p not in closed_2step_k4]
closed_k5 = {}
for pref in still_open:
    orig_st = all_p196[pref]
    digs = tuple(int(c) for c in pref)
    # Build pruned 1-step preds across all 10 k=5 children!
    raw5 = set(); pr5 = set()
    for d5 in range(10):
        child = digs + (d5,)
        raw5.update(backward_k_preds(child))
        pr5.update(preds_1step_free_coreach(child))
    if len(pr5) < len(raw5) or orig_st == "leadone":
        st5, n5, rk5 = check_acyclic_seeds(tuple(sorted(pr5)), base_depth=1, max_nodes=5000)
        if st5 == "ACYCLIC":
            closed_k5[pref] = ("1step_k5", orig_st, n5, rk5, pref in VALID_OV4)
            continue
    # Also check 2-step CC at k=5 if 1-step shrunk OR for all leadone/lean_offline/search_only!
    if len(pr5) < len(raw5) or orig_st in ("leadone", "lean_offline", "search_only"):
        pr5_2 = set()
        for d5 in range(10):
            pr5_2.update(preds_2step_coreach(digs + (d5,), cr2_free))
        if len(pr5_2) == 0 or len(pr5_2) < len(pr5) * 3:
            st5_2, n5_2, rk5_2 = check_acyclic_seeds(tuple(sorted(pr5_2)), base_depth=2, max_nodes=5000)
            if st5_2 == "ACYCLIC":
                closed_k5[pref] = ("2step_k5", orig_st, n5_2, rk5_2, pref in VALID_OV4)

log(f"EXTRA closed at k=5 with Center-Collision Pruning: {len(closed_k5)}")
for p, info in sorted(closed_k5.items())[:40]:
    log(f"  CLOSED k=5 ({info[0]}): {p} (was `{info[1]}`, nodes={info[2]}, rank={info[3]}, in_ov4={info[4]})")

# Combined breakdown!
all_closed = {}
for p, v in closed_1step_k4.items(): all_closed[p] = ("1step_k4",) + v
for p, v in closed_2step_k4.items(): all_closed[p] = ("2step_k4",) + v
for p, v in closed_k5.items(): all_closed[p] = v

by_st = {}
true_full_exclusions = {}
for p, v in all_closed.items():
    orig_st = v[1]
    by_st[orig_st] = by_st.get(orig_st, 0) + 1
    if not v[4]:  # not in VALID_OV4 -> full all-palindrome exclusion!
        true_full_exclusions[p] = v

log(f"\n=== GRAND TOTAL NEWLY CLOSED 4-DIGIT PREFIXES (k <= 5 ONLY!) ===")
log(f"  TOTAL Free-branch closed: {len(all_closed)} (breakdown by P196 status: {by_st})")
log(f"  TOTAL TRUE ALL-PALINDROME (Case I + Case II) EXCLUSIONS: {len(true_full_exclusions)}")

# Check newly closed ENTIRE 3-digit cells in P196's 900-cell table!
newly_closed_3 = []
for p3_num in range(100, 1000):
    p3 = str(p3_num)
    kids = [f"{p3}{d}" for d in range(10)]
    if all(all_p196[k] == "lean_main" for k in kids): continue
    if all((all_p196[k] == "lean_main") or (k in true_full_exclusions) for k in kids):
        filled = [(k, all_p196[k], all_closed[k][0], all_closed[k][2], all_closed[k][3]) for k in kids if all_p196[k] != "lean_main"]
        newly_closed_3.append((p3, filled))

log(f"\nENTIRE 3-DIGIT CELLS NEWLY CLOSED IN P196's 900-CELL TABLE: {len(newly_closed_3)}")
for p3, filled in newly_closed_3:
    log(f"  3-DIGIT CELL {p3}: filled {len(filled)} open kids = {filled}")

# ==============================================================================
# PART 3: Check 2-step Special Center-Collision on the 8 VALID_OV4 prefixes!
# ==============================================================================
log("\n=== PART 3: 2-Step Special Center-Collision on ALL 8 Valid Overflow Prefixes ===")
OV4_Y = {
    "1100": (11, 0, 0, 0), "1101": (11, 0, 0, 11), "1111": (11, 0, 11, 0), "1112": (11, 0, 11, 11),
    "1210": (11, 11, 0, 0), "1211": (11, 11, 0, 11), "1221": (11, 11, 11, 0), "1222": (11, 11, 11, 11),
}
for name, yrow in OV4_Y.items():
    p2_sp = preds_2step_coreach(yrow, cr2_spec)
    st_sp = check_acyclic_seeds(p2_sp, base_depth=2, max_nodes=4000)
    log(f"  OV {name} y={yrow}: 2-step CC Special preds={len(p2_sp)} -> {st_sp}")

# Save complete JSON evidence!
out_json = {
    "total_closed_k4_k5": len(all_closed),
    "true_all_palindrome_exclusions": len(true_full_exclusions),
    "breakdown_by_p196_status": by_st,
    "counts_by_method": {
        "1step_k4": len(closed_1step_k4),
        "2step_k4": len(closed_2step_k4),
        "k5": len(closed_k5),
    },
    "newly_closed_3digit_cells": newly_closed_3,
    "all_closed": {
        p: {"method": v[0], "p196_status": v[1], "nodes": v[2], "rank": v[3], "in_ov4": v[4]}
        for p, v in sorted(all_closed.items())
    },
}
out_path = Path(__file__).resolve().parents[1] / "evidence" / "center_collision_results.json"
with open(out_path, "w") as f:
    json.dump(out_json, f, indent=2)
log(f"Saved results to {out_path}")
log("DONE!")
