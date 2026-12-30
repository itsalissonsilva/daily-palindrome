"""Line 3: Carry dynamics — exact block transition law with boundary carries,
complete classification of 1-step & 2-step witness blocks, No-Go test for closed
interior witness families (w=1,2,3), delayed-hit controls 89/98, and exact Special preimages.
"""
import itertools
import json
import os
import random

RUN_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def step(n: int) -> int:
    return n + int(str(n)[::-1])


def is_pal(n: int) -> bool:
    s = str(n)
    return s == s[::-1]


def pairs_lsd(n: int) -> list[int]:
    d = [int(c) for c in str(n)][::-1]
    L = len(d)
    return [d[i] + d[L - 1 - i] for i in range(L)]


def block_image(B: tuple[int, ...], a: int, b: int, g: int) -> tuple[int, ...]:
    """Exact transition law for a contiguous interior block B = (p_i, ..., p_{i+w-1})
    with low incoming carry a = c_i, high incoming carry b = c_{L-i-w}, and global overflow g.
    Returns:
      - if g == 0: tuple of length w = (p'_i, ..., p'_{i+w-1})
      - if g == 1: tuple of length w - 1 = (p'_{i+1}, ..., p'_{i+w-1})
        (because p'_{i+r} = y_{i+r} + y_{L-(i+r)} = y_{i+r} + y_{L-1-(i+r-1)}, using col i+r-1!)
    """
    w = len(B)
    # Low scan forward: r = 0 .. w-1
    c = a
    ylo = [0] * w
    for r in range(w):
        s = B[r] + c
        ylo[r] = s % 10
        c = s // 10
    # High scan backward in r: r = w-1 down to 0 (corresponds to columns L-i-w .. L-1-i)
    h = b
    yhi = [0] * w  # yhi[r] = y_{L-1-(i+r)}
    for r in range(w - 1, -1, -1):
        s = B[r] + h
        yhi[r] = s % 10
        h = s // 10
    if g == 0:
        return tuple(ylo[r] + yhi[r] for r in range(w))
    else:
        return tuple(ylo[r] + yhi[r - 1] for r in range(1, w))


print("=== LINE 3.1: VALIDATE BLOCK TRANSITION LAW AGAINST REAL INTEGERS (n=1..50000) ===")
mismatches = 0
for n in range(100, 50000):
    ps = pairs_lsd(n)
    L = len(ps)
    c = [0]
    for p in ps:
        c.append((p + c[-1]) // 10)
    g = c[L]
    ps2 = pairs_lsd(step(n))
    for w in (1, 2, 3):
        if w > L:
            continue
        for i in range(L - w + 1):
            B = tuple(ps[i : i + w])
            a = c[i]
            b = c[L - i - w]
            img = block_image(B, a, b, g)
            if g == 0:
                actual = tuple(ps2[i : i + w])
            else:
                actual = tuple(ps2[i + 1 : i + w])
            if img != actual:
                mismatches += 1
                if mismatches <= 5:
                    print("  MISMATCH:", n, i, w, g, B, a, b, img, actual)
print(f"Block transition law check (n=100..49999, w=1,2,3): mismatches={mismatches}")


print("\n=== LINE 3.2: EXACT CLASSIFICATION OF UNCONDITIONAL 2-STEP WITNESS BLOCKS (w=1,2,3) ===")
# A block B of width w is a "strong 2-step witness" if for EVERY (a,b,g) in {0,1}^3,
# block_image(B, a, b, g) contains:
#   (i) at least one entry >= 10 (kills Free at step 1 -> no carry-free pal at step 2), AND
#   (ii) at least one entry not in {0, 11} (kills Special at step 1 -> no overflow pal at step 2).
# Wait: remember g=1 ALREADY kills Special globally (by our theorem that no overflow step can reach Special!),
# so for g=1 we ONLY need at least one entry >= 10!!
# Let's check BOTH with and without using the g=1 -> not Special lemma!

for w in (1, 2, 3):
    kills_free_g0 = 0
    kills_spec_g0 = 0
    kills_both_g0 = 0
    kills_both_all_g = 0
    kills_both_with_lemma = 0
    sample_all_g = []
    for B in itertools.product(range(19), repeat=w):
        ok_free_g0 = all(any(x >= 10 for x in block_image(B, a, b, 0)) for a in (0, 1) for b in (0, 1))
        ok_spec_g0 = all(any(x not in (0, 11) for x in block_image(B, a, b, 0)) for a in (0, 1) for b in (0, 1))
        if w >= 2:
            ok_free_g1 = all(any(x >= 10 for x in block_image(B, a, b, 1)) for a in (0, 1) for b in (0, 1))
            ok_spec_g1 = all(any(x not in (0, 11) for x in block_image(B, a, b, 1)) for a in (0, 1) for b in (0, 1))
        else:
            ok_free_g1 = False
            ok_spec_g1 = False
        if ok_free_g0:
            kills_free_g0 += 1
        if ok_spec_g0:
            kills_spec_g0 += 1
        if ok_free_g0 and ok_spec_g0:
            kills_both_g0 += 1
        if ok_free_g0 and ok_spec_g0 and ok_free_g1 and ok_spec_g1:
            kills_both_all_g += 1
            if len(sample_all_g) < 10:
                sample_all_g.append(B)
        if ok_free_g0 and ok_spec_g0 and ok_free_g1:
            kills_both_with_lemma += 1
    tot = 19**w
    print(f"  w={w} (total {tot:4d}): g=0 kills Free={kills_free_g0}, Special={kills_spec_g0}, Both={kills_both_g0} | "
          f"ALL g kills Both (local)={kills_both_all_g}, (with g=1->!Special lemma)={kills_both_with_lemma}")
    if w == 2:
        # Print exact characterization of w=2 blocks killing Both for all g!
        set_all = [B for B in itertools.product(range(19), repeat=2)
                   if all(any(x >= 10 for x in block_image(B, a, b, 0)) and any(x not in (0, 11) for x in block_image(B, a, b, 0)) for a in (0, 1) for b in (0, 1))
                   and all(any(x >= 10 for x in block_image(B, a, b, 1)) for a in (0, 1) for b in (0, 1))]
        print(f"    w=2 exact count (with g=1->!Special): {len(set_all)} / 361")
        # Check which values of (B[0], B[1]) appear!
        by_first = {}
        for x, y in set_all:
            by_first.setdefault(x, []).append(y)
        for x in sorted(by_first):
            print(f"      p_i={x:2d}: p_{{i+1}} in {by_first[x]}")


print("\n=== LINE 3.3: NO-GO TEST FOR CLOSED INTERIOR WITNESS FAMILIES (w=1, w=2, w=3) ===")
# Can EVERY block B in {0..18}^w appear inside a verified non-Lychrel integer n (an integer whose orbit hits a palindrome)?!
def check_block_coverage(w: int, search_limit: int = 200000):
    seen_blocks = {}  # block -> (n, hit_step)
    total = 19**w
    # First scan small integers 1..search_limit that hit a palindrome within 30 steps
    for n in range(1, search_limit):
        cur = n
        hit = None
        for t in range(1, 35):
            cur = step(cur)
            if is_pal(cur):
                hit = t
                break
        if hit is None:
            continue
        ps = pairs_lsd(n)
        for i in range(len(ps) - w + 1):
            B = tuple(ps[i : i + w])
            if B not in seen_blocks:
                seen_blocks[B] = (n, hit)
        if len(seen_blocks) == total:
            break
    missing = total - len(seen_blocks)
    print(f"  w={w}: covered {len(seen_blocks)}/{total} blocks from seeds < {search_limit} (missing={missing})")
    if missing > 0 and w <= 3:
        # Actively construct non-Lychrel integers containing each missing block B!
        # Embed B at position 1 inside a length (2*w + 2) or (2*w + 4) number with small outer digits!
        miss_list = [B for B in itertools.product(range(19), repeat=w) if B not in seen_blocks]
        rng = random.Random(42)
        still_missing = []
        for B in miss_list:
            found = None
            for trial in range(80):
                pad_out = rng.randint(1, 2)
                pad_in = rng.randint(0, 2)
                L = 2 * (pad_out + w + pad_in) + rng.randint(0, 1)
                digits = [0] * L
                # outer pad
                for j in range(pad_out):
                    d1 = rng.randint(1 if j == 0 else 0, 9)
                    d2 = rng.randint(0, 9)
                    digits[L - 1 - j] = d1
                    digits[j] = d2
                # embed B at indices pad_out .. pad_out + w - 1
                for r, p in enumerate(B):
                    lo = max(0, p - 9)
                    hi = min(9, p)
                    d_lo = rng.randint(lo, hi)
                    d_hi = p - d_lo
                    idx = pad_out + r
                    digits[idx] = d_lo
                    digits[L - 1 - idx] = d_hi
                # inner pad
                for idx in range(pad_out + w, (L + 1) // 2):
                    if idx == L - 1 - idx:
                        digits[idx] = rng.randint(0, 9)
                    else:
                        digits[idx] = rng.randint(0, 9)
                        digits[L - 1 - idx] = rng.randint(0, 9)
                if digits[-1] == 0:
                    continue
                num = 0
                for dg in reversed(digits):
                    num = num * 10 + dg
                # verify B is in pairs_lsd(num)
                ps = pairs_lsd(num)
                if tuple(ps[pad_out : pad_out + w]) != B:
                    continue
                cur = num
                for t in range(1, 45):
                    cur = step(cur)
                    if is_pal(cur):
                        found = (num, t)
                        break
                if found:
                    seen_blocks[B] = found
                    break
            if not found:
                still_missing.append(B)
        print(f"    After targeted construction: covered {len(seen_blocks)}/{total} (still missing={len(still_missing)})")
        if still_missing:
            print("    Sample missing:", still_missing[:10])
    return seen_blocks

cov1 = check_block_coverage(1, 500)
cov2 = check_block_coverage(2, 50000)
cov3 = check_block_coverage(3, 50000)

# Save w=2 witness table for Lean formalization!
if len(cov2) == 361:
    max_n = max(v[0] for v in cov2.values())
    max_t = max(v[1] for v in cov2.values())
    print(f"  ALL 361 w=2 blocks covered! max witness n={max_n}, max hit step={max_t}")
    # Also find minimal-delay or smallest-n cover set (a tiny subset of seeds that covers ALL 361 blocks!)
    # Greedy set cover!
    seed_to_blocks = {}
    for B, (n, t) in cov2.items():
        seed_to_blocks.setdefault((n, t), set()).add(B)
    # Also check seeds up to 50000 to pick seeds covering many blocks simultaneously!
    uncovered = set(cov2.keys())
    cover_seeds = []
    # Check candidates from cov2 values
    cands = {}
    for n, t in set(cov2.values()):
        ps = pairs_lsd(n)
        blks = {tuple(ps[i : i + 2]) for i in range(len(ps) - 1)}
        cands[(n, t)] = blks
    while uncovered:
        best = max(cands.items(), key=lambda kv: (len(kv[1] & uncovered), -kv[0][1], -kv[0][0]))
        cover_seeds.append((best[0][0], best[0][1], len(best[1] & uncovered)))
        uncovered -= best[1]
    print(f"  Greedy cover of ALL 361 w=2 blocks uses only {len(cover_seeds)} non-Lychrel integers! (max t={max(x[1] for x in cover_seeds)})")
    with open(os.path.join(RUN_DIR, "evidence", "w2_nogo_cover.json"), "w", encoding="utf-8") as f:
        json.dump({"total_blocks": 361, "cover_size": len(cover_seeds), "seeds": cover_seeds}, f, indent=2)


print("\n=== LINE 3.4: DELAYED-HIT CONTROLS (89 & 98) vs 196 WITNESS TRACKING ===")
W_strong = {6, 7, 8, 16, 17, 18}
for name, seed, steps in [("89 (control)", 89, 24), ("98 (control)", 98, 24), ("196 (first 30)", 196, 30)]:
    print(f"\n  Trajectory witness profile: {name}")
    x = seed
    for t in range(steps + 1):
        ps = pairs_lsd(x)
        L = len(ps)
        half = ps[: (L + 1) // 2]
        n_gen = sum(1 for p in ps if p >= 10)
        n_non011 = sum(1 for p in ps if p not in (0, 11))
        n_strong2 = sum(1 for i in range(L - 1) if ps[i] in W_strong and ps[i + 1] in W_strong)
        if name.startswith("89") or t in (0, 1, 2, 10, 20, 23, 24, 30):
            print(f"    t={t:2d} L={L:2d} pal={str(is_pal(x)):5s} gen={n_gen:2d} non011={n_non011:2d} W2={n_strong2:2d} half_ps={half}")
        x = step(x)
