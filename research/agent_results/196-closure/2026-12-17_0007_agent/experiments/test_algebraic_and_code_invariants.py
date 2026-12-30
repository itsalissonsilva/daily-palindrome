"""Track 2: Deep Algebraic, Ancestry, Growth-Code, and Endpoint-Test Comparison.
1. Backward ancestry test on sub1 (spectral_twin) and sub2 (matching_prefix):
   Do sub1 or sub2 even HAVE 1-step, 2-step, or d-step genuine decimal predecessors?!
   (Uses exact FoldInverse / ordered_ancestry backward parity + carry check!)
2. Polynomial & valuation comparison on P_t(z) across real 196 (t=2115..4025),
   delayed seed 1000206827388999999095750 (t=0..292), sub1, sub2:
   - Check v_2, v_3, v_5, v_11 of P_t(z) at z = 1, -1, 2, -2, 3, 10
   - Check the exact EndpointTest carry-layer bitmask m across ALL blocks w=3..1679 of 196!
3. Check the EXACT growth-code transition anatomy:
   - On 196 checkpoints (w=3..1679), how many adjacent pairs satisfy q_j = u_{j-1} + tau(u_j) >= 10?
   - What is the EXACT minimum of (a) exceptional symbols u in {-1, 10}, (b) carry-creating
     pairs u_{j-1} + tau(u_j) >= 10, (c) multi-stay common carry columns?
   - How does `delayed_t287` differ from ALL checkpoints of 196 at width >= 100?
"""
import json
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT))

from research.first_depth import step, row
from research.spectral_twins import comparison, matching_prefix
from research.width_return import block, carry_word, endpoint

EV = Path(__file__).resolve().parent.parent / "evidence"


def has_predecessor_row(z_row):
    """Exact dynamic-programming test for whether a symmetric mirror-sum row `z_row`
    has AT LEAST ONE genuine legal parent mirror-sum row `p` (under stay g=0 OR growth g=1)!
    Uses the exact FoldInverse outside-in DP (from FoldInverse.lean `back`)!
    """
    L = len(z_row)
    res = {}
    for g in (0, 1):
        w_p = L - g
        if w_p <= 0:
            res[g] = False
            continue
        # Outside-in states at index i (reading pairs (i, w_p-1-i)):
        # state = (a, b, c_hi_prev) where:
        #   a = low carry INTO position i (starts 0)
        #   b = high carry OUT OF position w_p-1-i (starts g)
        #   c_hi_prev = previous high output digit (starts 1 for g=1, 0 for g=0)
        # Transition at position i with parent sum q in 0..18 (q >= 1 if i == 0):
        #   for f in {0,1} (low carry out), e in {0,1} (high carry in):
        #     q + a == 10*f + l (0 <= l <= 9)
        #     q + e == 10*b + h (0 <= h <= 9)
        #     z_row[i] == l + (h if g==0 else c_hi_prev)
        #     next state: (f, e, 0 if g==0 else h)
        cur = {(0, g, 1 if g == 1 else 0)}
        half = w_p // 2
        for i in range(half):
            nxt = set()
            v = z_row[i]
            q_lo = 1 if i == 0 else 0
            for a, b, c in cur:
                for f in (0, 1):
                    for e in (0, 1):
                        if g == 0:
                            num = v + 10 * (f + b) - a - e
                            if num % 2 != 0:
                                continue
                            q = num // 2
                        else:
                            q = v + 10 * f - a - c
                        if not (q_lo <= q <= 18):
                            continue
                        if (q + a) // 10 != f or (q + e) // 10 != b:
                            continue
                        l = (q + a) % 10
                        h = (q + e) % 10
                        if v != l + (h if g == 0 else c):
                            continue
                        nxt.add((f, e, 0 if g == 0 else h))
            cur = nxt
            if not cur:
                break
        if not cur:
            res[g] = False
            continue
        if w_p % 2 == 0:
            # Even parent width: meet at center i = half
            ok = any(a == b and (g == 0 or z_row[half] == 2 * c) for a, b, c in cur)
        else:
            # Odd parent width: single center position i = half with even q = 2*d
            v = z_row[half]
            q_lo = 1 if half == 0 else 0
            ok = False
            for a, b, c in cur:
                for f in (0, 1):
                    for e in (0, 1):
                        if not (f == b and e == a):
                            continue
                        if g == 0:
                            num = v + 10 * (f + b) - a - e
                            if num % 2 != 0:
                                continue
                            q = num // 2
                        else:
                            q = v + 10 * f - a - c
                        if not (q_lo <= q <= 18 and q % 2 == 0):
                            continue
                        if (q + a) // 10 != f or (q + e) // 10 != b:
                            continue
                        l = (q + a) % 10
                        h = (q + e) % 10
                        if v == l + (h if g == 0 else c):
                            ok = True
                            break
                    if ok:
                        break
                if ok:
                    break
        res[g] = ok
    return res


def main():
    print("=== PART 1: Do sub1 (spectral_twin) and sub2 (matching_prefix) even have 1-step parents?! ===", flush=True)
    x = 196
    for _ in range(2115):
        x = step(x)
    anc = x
    sub1 = comparison()
    sub2 = matching_prefix()
    sub2_2118 = step(step(step(sub2)))

    ancestry_check = {}
    for name, val in [
        ("196_t2115_control", anc),
        ("sub1_spectral_twin", sub1),
        ("sub2_matching_prefix", sub2),
        ("sub2_at_2118", sub2_2118),
    ]:
        r = row(val)
        par = has_predecessor_row(r)
        print(f"  {name:22s} (w={len(r)}): has_stay_parent={par[0]}, has_growth_parent={par[1]}", flush=True)
        ancestry_check[name] = {"width": len(r), "stay_parent": par[0], "growth_parent": par[1]}

    # Also test: if sub2 has NO parent (or has one), check how many steps back `sub2_at_2118` can go!
    # Wait: sub2_at_2118 clearly has >=3 parents (from sub2), so check sub2 itself!
    # Also check ALL small-width variations of sub2 (`matching_prefix(half_width=23..30)`)!
    for hw in (23, 25, 30):
        s2h = matching_prefix(half_width=hw)
        par = has_predecessor_row(row(s2h))
        print(f"  matching_prefix(hw={hw}) (w={2*hw}): stay_parent={par[0]}, growth_parent={par[1]}", flush=True)

    print("\n=== PART 2: Complete EndpointTest & Growth-Code Profile of 196 (w=3..1679) vs Delayed Seed ===", flush=True)
    # Trace 196 from step 1 (887, w=3) through w = 1680 (~4025 steps)
    cur = step(196)  # 887 (growth checkpoint!)
    t = 1
    cp_stats = []
    min_layer_carries_by_k = {1: 10**9, 2: 10**9, 3: 10**9, 4: 10**9}
    min_exc_after_w100 = (10**9, None)
    k_counts = Counter()
    zero_common_col_widths = []
    while len(str(cur)) <= 1680:
        w = len(str(cur))
        z, masks = block(cur)
        k = len(masks)
        k_counts[k] += 1
        p = row(cur)
        c = [0] * (w + 1)
        for i in range(w):
            c[i + 1] = (p[i] + c[i]) // 10
        exc = sum(1 for i in range(w) if p[i] == 9 and c[i + 1] != c[w - i])
        if w >= 100 and exc < min_exc_after_w100[0]:
            min_exc_after_w100 = (exc, (t, w, k))
        if k > 0:
            layer_counts = [str(m).count("1") for m in masks]
            mc = min(layer_counts)
            if w >= 100 and mc < min_layer_carries_by_k[k]:
                min_layer_carries_by_k[k] = mc
            # Check common carrying column across all k stays
            strs = [str(m).zfill(w + 1) for m in masks]
            if not any(all(ch == "1" for ch in col) for col in zip(*strs)):
                zero_common_col_widths.append((t, w, k))
        cur = z
        t += 1 + k

    print(f"  196 checkpoints w=3..1680: total={sum(k_counts.values())}, k_dist={dict(sorted(k_counts.items()))}")
    print(f"  w>=100 min exc(-1,10) in u: {min_exc_after_w100}")
    print(f"  w>=100 min single-stay carry count by k: {min_layer_carries_by_k}")
    print(f"  widths without a common carrying column across all k stays: count={len(zero_common_col_widths)}, first10={zero_common_col_widths[:10]}")

    # Trace delayed seed 1000206827388999999095750 from its first growth checkpoint up to failure at t=292!
    d = 1000206827388999999095750
    dt = 0
    while len(str(step(d))) == len(str(d)):
        d = step(d)
        dt += 1
    d_cps = []
    while dt < 292:
        w = len(str(d))
        z, masks = block(d)
        k = len(masks)
        p = row(d)
        c = [0] * (w + 1)
        for i in range(w):
            c[i + 1] = (p[i] + c[i]) // 10
        exc = sum(1 for i in range(w) if p[i] == 9 and c[i + 1] != c[w - i])
        lc = [str(m).count("1") for m in masks]
        d_cps.append({"t": dt, "w": w, "k": k, "exc_u": exc, "stay_carries": lc})
        d = z
        dt += 1 + k

    print(f"\n  Delayed seed last 10 checkpoints before failure (t=292):")
    for rec in d_cps[-10:]:
        print(f"    t={rec['t']:3d} w={rec['w']:3d} k={rec['k']} exc_u={rec['exc_u']:2d} stay_carries={rec['stay_carries']}")

    print("\n=== PART 3: Valuation & Polynomial Spectrum Check P_t(z) on 196 vs Delayed Seed ===", flush=True)
    def poly_eval_mod(p_row, z_val, mod):
        acc = 0
        pw = 1
        for v in p_row:
            acc = (acc + v * pw) % mod
            pw = (pw * z_val) % mod
        return acc

    def v_p(n, prime):
        if n == 0:
            return 999
        c = 0
        while n % prime == 0:
            n //= prime
            c += 1
        return c

    # Check P_t(1) = 2*s(n_t), P_t(-1), P_t(2), P_t(-2), P_t(3) valuations on 196 at t=2115..2125 vs delayed t=287..292
    x = anc
    print("  196 (t=2115..2122): t, w, v2(P(1)), P(1)%9, v11(P(-1)), P(2)%7, P(3)%13")
    for off in range(8):
        pr = row(x)
        p1 = sum(pr)
        pm1 = sum((1 if i % 2 == 0 else -1) * v for i, v in enumerate(pr))
        print(f"    t={2115+off} w={len(pr)} v2(P1)={v_p(p1,2)} P1%9={p1%9} v11(Pm1)={v_p(abs(pm1),11)} P2%7={poly_eval_mod(pr,2,7)} P3%13={poly_eval_mod(pr,3,13)}")
        x = step(x)

    d_cur = 1000206827388999999095750
    for _ in range(287):
        d_cur = step(d_cur)
    print("  delayed (t=287..292): t, w, v2(P1), P1%9, v11(Pm1), P2%7, P3%13")
    for off in range(6):
        pr = row(d_cur)
        p1 = sum(pr)
        pm1 = sum((1 if i % 2 == 0 else -1) * v for i, v in enumerate(pr))
        print(f"    t={287+off} w={len(pr)} v2(P1)={v_p(p1,2)} P1%9={p1%9} v11(Pm1)={v_p(abs(pm1),11)} P2%7={poly_eval_mod(pr,2,7)} P3%13={poly_eval_mod(pr,3,13)}")
        d_cur = step(d_cur)

    out = {
        "ancestry_1step": ancestry_check,
        "196_w3_1680": {
            "k_dist": dict(k_counts),
            "min_exc_after_w100": min_exc_after_w100,
            "min_layer_carries_by_k_w100": min_layer_carries_by_k,
            "zero_common_col_count": len(zero_common_col_widths),
        },
        "delayed_last10_cps": d_cps[-10:],
    }
    (EV / "algebraic_and_ancestry_analysis.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
    print("\nSaved evidence/algebraic_and_ancestry_analysis.json", flush=True)


if __name__ == "__main__":
    main()
