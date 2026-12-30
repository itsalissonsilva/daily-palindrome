"""Initial survey of P196 RESULTS.md + concrete baseline tests on Lines 1, 2, 3."""
import json
import os
import re

RUN_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
EXT_DIR = os.path.join(RUN_DIR, "evidence", "external")


def step(n: int) -> int:
    return n + int(str(n)[::-1])


def is_pal(n: int) -> bool:
    s = str(n)
    return s == s[::-1]


def digits_lsd(n: int) -> list[int]:
    if n == 0:
        return [0]
    out = []
    while n:
        out.append(n % 10)
        n //= 10
    return out


def pairs_lsd(n: int) -> list[int]:
    d = digits_lsd(n)
    L = len(d)
    return [d[i] + d[L - 1 - i] for i in range(L)]


def classify_next(n: int) -> str:
    ps = pairs_lsd(n)
    if max(ps) < 10:
        return "carry-free"
    if all(p in (0, 11) for p in ps):
        return "overflow"
    return "miss"


print("=== 1. P196 RESULTS.MD SURVEY ===")
results_md = open(os.path.join(EXT_DIR, "P196_RESULTS.md"), encoding="utf-8").read()
headings = re.findall(r"^(#{2,3}\s+.+)$", results_md, flags=re.M)
print(f"Total ##/### headings in P196_RESULTS.md: {len(headings)}")
keywords = ("overflow", "112", "1123", "1121", "window", "saturat", "carry", "invar", "special", "degen", "backward", "620", "obstruction", "predecessor")
for h in headings:
    if any(kw in h.lower() for kw in keywords):
        print(" ", h)

# Search for overflow / special / 1123 mentions in P196_RESULTS.md
print("\nMentions of '1123' or 'Special' or '{0, 11}' or 'overflow' in P196_RESULTS.md:")
for m in re.finditer(r"(1123|1121|11299541|\{0,\s*11\}|carry-free|all.*11|5,\s*6)", results_md, flags=re.I):
    start = max(0, m.start() - 80)
    end = min(len(results_md), m.end() + 120)
    snippet = results_md[start:end].replace("\n", " ")
    print("  MATCH:", snippet)

print("\n=== 2. CHECK P196 DELAY>100 SEEDS FROM prefix4_status.csv ===")
seeds_11xx = [
    ("1112", 10025032899399127, 113),
    ("1113", 11000304902690, 136),
    ("1114", 18317699990, 119),
    ("1115", 10000003517780, 106),
    ("1129", 106403020849896969977, 113),
    ("620", 19014942070, 12),
    ("89", 89, 24),
    ("98", 98, 24),
]
for label, s0, exp_t in seeds_11xx:
    x = s0
    hit = None
    for t in range(1, exp_t + 5):
        kind = classify_next(x)
        nx = step(x)
        if is_pal(nx):
            hit = (t, kind, str(nx)[:12], len(str(nx)))
            break
        x = nx
    print(f"  [{label}] seed={s0} -> first hit={hit}")

print("\n=== 3. OVERFLOW PALINDROME ANCESTRY PROBE (ALL SEEDS 1..200000) ===")
max_ov_depth = (0, None, None)
ov_depth_hist = {}
for seed in range(1, 200001):
    x = seed
    for t in range(1, 60):
        kind = classify_next(x)
        nx = step(x)
        if is_pal(nx):
            if kind == "overflow":
                ov_depth_hist[t] = ov_depth_hist.get(t, 0) + 1
                if t > max_ov_depth[0]:
                    max_ov_depth = (t, seed, nx)
            break
        x = nx
print("  Overflow first-hit depth histogram (seeds 1..200000):", sorted(ov_depth_hist.items()))
print("  Max overflow first-hit depth:", max_ov_depth)

# Also check if ANY non-first hit in seeds 1..50000 is an overflow palindrome at t >= 2
max_any_ov = (0, None, None)
for seed in range(1, 50001):
    x = seed
    for t in range(1, 30):
        kind = classify_next(x)
        nx = step(x)
        if kind == "overflow":
            if t > max_any_ov[0]:
                max_any_ov = (t, seed, nx)
        x = nx
print("  Max overflow ANY-hit depth (seeds 1..50000, t<=29):", max_any_ov)

print("\n=== 4. CHECK 1112 SEED 10025032899399127 LAST 5 STEPS ===")
x = 10025032899399127
traj = [x]
for t in range(1, 115):
    x = step(x)
    traj.append(x)
    if is_pal(x):
        print(f"  Hit at t={t}, len={len(str(x))}, prefix={str(x)[:10]}, kind={classify_next(traj[-2])}")
        break

print("\n=== 5. LINE 1: TWO-OBSERVATION COLLISION ANATOMY (t=23) ===")
x23 = 196
for _ in range(23):
    x23 = step(x23)
z23 = 900502875998
for name, n0 in [("196@t=23", x23), ("comp z  ", z23)]:
    n1 = step(n0)
    n2 = step(n1)
    print(f"  {name}: n0={n0} (ps={pairs_lsd(n0)})")
    print(f"            n1={n1} (ps={pairs_lsd(n1)})")
    print(f"            n2={n2} pal={is_pal(n2)}")
