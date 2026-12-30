"""Phase 2 concrete probes across all three lines:
- Check P196 prior art sections (saturation, overflow fibers, forward invariant, 1123)
- Line 3: Exact transducer T and exact backward preimage of Special (overflow palindromes)
- Line 1: Test multi-step window collisions (m=2,3,4; k=4..20; mod 99 and general M) and separating features for t=23
"""
import os
import re

RUN_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
EXT_DIR = os.path.join(RUN_DIR, "evidence", "external")

print("=== A. P196 PRIOR ART SECTIONS CHECK ===")
txt = open(os.path.join(EXT_DIR, "P196_RESULTS.md"), encoding="utf-8").read()
for sec in [
    "### Agent14CarryfreeSaturation",
    "### Agent51OverflowSaturation",
    "### Agent2OverflowFibers",
    "### Agent124ForwardInvariant",
    "### Agent105AllPredecessors",
    "### Agent8CommonOverflowDefect",
    "### Agent5StreamAgreementWindow",
]:
    idx = txt.find(sec)
    if idx != -1:
        end = txt.find("\n### ", idx + 5)
        chunk = txt[idx: end if end != -1 else idx + 1500]
        print(chunk[:900])
        print("-" * 60)

# Also check prefix4_status.csv statistics
csv_lines = open(os.path.join(EXT_DIR, "prefix4_status.csv"), encoding="utf-8").read().splitlines()[1:]
from collections import Counter
status_cnt = Counter()
leadone_by_3 = Counter()
cycle_112 = []
for line in csv_lines:
    parts = line.split(",")
    pref, st = parts[0], parts[1]
    status_cnt[st] += 1
    if st == "leadone":
        leadone_by_3[pref[:3]] += 1
    if pref.startswith("112"):
        cycle_112.append(line)
print("prefix4_status.csv counts:", dict(status_cnt))
print("leadone 3-digit prefixes count:", len(leadone_by_3), "sample:", list(leadone_by_3.items())[:15])
print("All 112x rows in prefix4_status.csv:")
for r in cycle_112:
    print(" ", r)

# Check if ANY of the 8 overflow-palindrome 4-digit prefixes are in prefix4_status.csv
print("\nThe 8 possible 4-digit overflow-palindrome prefixes in prefix4_status.csv:")
ov_prefs = {"1100", "1101", "1111", "1112", "1210", "1211", "1221", "1222"}
for line in csv_lines:
    if line.split(",")[0] in ov_prefs:
        print(" ", line)

print("\n=== B. EXACT TRANSDUCER TEST: PREIMAGES OF OVERFLOW PALINDROMES (Special) ===")
# Let's check exact small-width brute force first AND exact k-column backward graph from Special!
# Wait: for ANY overflow palindrome z = T(y), y has p_i(y) in {0, 11}, p_0(y) = 11.
# Let's check the exact k-column backward graph starting from ALL 2^(k-1) rows in {0, 11}^k with p_0 = 11!

def forward_k(w, u):
    k = len(w)
    c = 0
    ylo = []
    for i in range(k):
        s = w[i] + c
        ylo.append(s % 10)
        c = s // 10
    h = u
    yhi = [0] * k
    for j in range(k):
        i = k - 1 - j
        s = w[i] + h
        yhi[i] = s % 10
        h = s // 10
    g = h
    if g == 0:
        return tuple(ylo[i] + yhi[i] for i in range(k)), g
    else:
        return tuple([ylo[0] + 1] + [ylo[i] + yhi[i - 1] for i in range(1, k)]), g

def backward_k_preds(target):
    """Exact sound inverse of forward_k(w, u) == target for w in [0..18]^k with w[0]>=1."""
    k = len(target)
    preds = set()
    # We can build column by column from outside (i=0) to inside (i=k-1)!
    # State after column i: (low_carry c_{i+1}, high_carry_needed b_{i+1} = c_{L-1-i}, shifted_digit if g=1)
    for g in (0, 1):
        # Start at i=0: c_0 = 0, b_0 = g, s_0 = 1 (if g=1)
        def dfs(i, c_in, b_out, s_in, cur):
            if i == k:
                preds.add(tuple(cur))
                return
            t = target[i]
            p_start = 1 if i == 0 else 0
            for p in range(p_start, 19):
                y_lo = (p + c_in) % 10
                c_next = (p + c_in) // 10
                if g == 0:
                    y_hi_need = t - y_lo
                    if not (0 <= y_hi_need <= 9):
                        continue
                    # Need b_in in {0,1} such that (p + b_in) == y_hi_need + 10 * b_out
                    val = y_hi_need + 10 * b_out
                    b_in = val - p
                    if b_in in (0, 1):
                        cur.append(p)
                        dfs(i + 1, c_next, b_in, 0, cur)
                        cur.pop()
                else:
                    # t == y_lo + s_in
                    if y_lo + s_in != t:
                        continue
                    # Choose b_in in {0, 1} such that (p + b_in) // 10 == b_out
                    for b_in in (0, 1):
                        if (p + b_in) // 10 == b_out:
                            s_next = (p + b_in) % 10
                            cur.append(p)
                            dfs(i + 1, c_next, b_in, s_next, cur)
                            cur.pop()
        dfs(0, 0, g, 1, [])
    return preds

# Verify backward_k_preds against brute force for k=3!
for k_test in (2, 3):
    fwd_map = {}
    import itertools
    for w in itertools.product(range(1, 19), *[range(19)] * (k_test - 1)):
        for u in (0, 1):
            nw, g = forward_k(w, u)
            fwd_map.setdefault(nw, set()).add(w)
    mismatches = 0
    for target, true_preds in fwd_map.items():
        got = backward_k_preds(target)
        if got != true_preds:
            mismatches += 1
    print(f"  backward_k_preds brute-force verification k={k_test}: {len(fwd_map)} targets, mismatches={mismatches}")

# Now test backward BFS from Special rows (p_0 = 11, p_i in {0, 11}) for k = 2, 3, 4, 5!
for k in (2, 3, 4, 5):
    import itertools
    layer = set((11,) + rest for rest in itertools.product((0, 11), repeat=k - 1))
    print(f"\n  Special (overflow palindrome predecessor) k={k} backward layers (from {len(layer)} rows):")
    seen = set(layer)
    for d in range(1, 15):
        nxt = set()
        for r in layer:
            nxt.update(backward_k_preds(r))
        print(f"    depth {d:2d}: |layer|={len(nxt):6d}  new={len(nxt - seen):6d}  sample={sorted(nxt)[:4]}")
        if not nxt:
            print(f"    TERMINATED at depth {d}!")
            break
        if len(nxt) > 50000:
            print("    (stopped: layer > 50000)")
            break
        seen.update(nxt)
        layer = nxt

print("\n=== C. CHECK EXACT NON-PALINDROMIC ANCESTRY OF OVERFLOW PALINDROMES ===")
# For 12292 -> ... -> 1112111, let's inspect the exact trajectory!
x = 12292
for t in range(6):
    d = [int(c) for c in str(x)][::-1]
    ps = [d[i] + d[len(d) - 1 - i] for i in range(len(d))]
    print(f"  t={t}: x={x}  pal={str(x)==str(x)[::-1]}  ps={ps}")
    x = x + int(str(x)[::-1])
