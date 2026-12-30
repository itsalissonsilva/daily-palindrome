"""
EXACT Full-Length Pair-Sum Backward Inversion for Case II (Special / Overflow) Palindromes
AND Exact Cycle / Lifting Inspection for 1111000... and 121000...

Key Exact Theorem:
A symmetric vector p = (p_0, ..., p_{L-1}) in {0..18}^L is the pair-sum vector of a positive
L-digit integer n iff:
  (1) p_0 >= 1 (since leading digit d_{L-1} >= 1)
  (2) if L is odd, p_{(L-1)//2} is even (since p_mid = 2 * d_mid).
Furthermore, the map n -> pair_sums(T(n)) depends ONLY on p(n)!

Therefore, full-length backward inversion in pair-sum space has ZERO spurious interior carries
and is 100% exact for all positive integers!

Part 1: Exhaustively invert ALL Special (overflow) palindromes of output lengths 4..13
        (meaning y has length L = 3..12), finding the EXACT maximum non-palindromic
        first-hit ancestry depth into ANY overflow palindrome!
Part 2: Invert the two infinite open rays:
        - 111100...001111  (y = 6050...0506, L = 6..18)
        - 12100...00121    (y = 6600...0055, L = 5..18)
        Find the EXACT maximum non-palindromic ancestry depth as L grows!
Part 3: Inspect the k-column projected backward graph of `1111000...` and `121000...`
        at k=4..8 with larger caps to see WHY they didn't close at k=10 (cycles vs deep real trees!).
"""
from functools import lru_cache
import time

t0 = time.time()
def log(msg):
    print(f"[{time.time()-t0:6.2f}s] {msg}", flush=True)

def half_to_full(half, L):
    if L % 2 == 0:
        return half + half[::-1]
    else:
        return half + half[:-1][::-1]

def full_step_ps(p):
    """Exact forward step on a full-length symmetric pair-sum tuple p."""
    L = len(p)
    c = [0] * (L + 1)
    y = [0] * L
    for i in range(L):
        s = p[i] + c[i]
        y[i] = s % 10
        c[i + 1] = s // 10
    if c[L] == 1:
        y.append(1)
    Ly = len(y)
    return tuple(y[i] + y[Ly - 1 - i] for i in range(Ly))

def is_pal_ps(p):
    """Does a positive integer with pair-sum vector p necessarily produce a palindrome on T(n)?
    Wait: we want whether n ITSELF is a palindrome, vs T(n) is a palindrome!
    Notice: n is a palindrome => d_i = d_{L-1-i} => p_i = 2*d_i is EVEN for all i!
    Conversely, if ANY p_i is ODD, NO integer with pair-sum p can be a palindrome!
    If ALL p_i are EVEN, then the unique symmetric assignment d_i = p_i/2 IS a palindrome,
    AND if at least one p_i is in {2,4,6,8,10,12,14,16} (not 0 or 18) there ALSO exist NON-palindromic n
    with the SAME pair-sum vector p!
    Wait: that's crucial!! We should track:
      - Can a NON-PALINDROMIC n have pair-sum p? Yes iff NOT (all p_i in {0, 18})!
      - Does T(n) equal a palindrome? Yes iff Free(p) or Special(p)!
    """
    return all(x < 10 for x in p) or all(x in (0, 11) for x in p)

def full_exact_preds(target_full):
    """
    Given a full-length symmetric pair-sum tuple target_full of length Lt,
    return ALL valid full-length symmetric pair-sum tuples p (length L = Lt or Lt-1)
    such that full_step_ps(p) == target_full!
    """
    Lt = len(target_full)
    results = []

    # Case g = 0: L = Lt, c_0 = 0, c_L = 0
    # Match columns from outside in: i = 0, 1, ..., mid-1
    # Maintain c_in = c_i (starts at 0) and b_out = c_{L-i} (starts at 0).
    # When L = 2m: at i = m, we REQUIRE c_in == b_out (since c_m == c_{L-m}!)
    # When L = 2m+1: at i = m (center col!), p_m must be EVEN, and
    #   (p_m + c_in) // 10 == b_out, and 2 * ((p_m + c_in) % 10) == target_full[m]!
    L = Lt
    m = L // 2
    odd = (L % 2 == 1)

    def dfs0(i, c_in, b_out, acc):
        if i == m:
            if not odd:
                if c_in == b_out:
                    half = tuple(acc)
                    results.append(half + half[::-1])
            else:
                # Center column p_m in {0, 2, ..., 18} (and >= 2 if L==1)
                t = target_full[m]
                if t % 2 != 0:
                    return
                y_mid = t // 2
                if y_mid >= 10:
                    return
                p = y_mid + 10 * b_out - c_in
                p_min = 2 if m == 0 else 0
                if p_min <= p <= 18 and p % 2 == 0 and (p + c_in) // 10 == b_out and (p + c_in) % 10 == y_mid:
                    half = tuple(acc) + (p,)
                    results.append(half + half[:-1][::-1])
            return
        t = target_full[i]
        p_min = 1 if i == 0 else 0
        for c_next in (0, 1):
            for b_in in (0, 1):
                num = t + 10 * (b_out + c_next) - c_in - b_in
                if num < 0 or (num & 1):
                    continue
                p = num >> 1
                if p < p_min or p > 18:
                    continue
                if (p + c_in) // 10 != c_next or (p + b_in) // 10 != b_out:
                    continue
                if (p + c_in) % 10 + (p + b_in) % 10 != t:
                    continue
                acc.append(p)
                dfs0(i + 1, c_next, b_in, acc)
                acc.pop()

    dfs0(0, 0, 0, [])

    # Case g = 1: L = Lt - 1 >= 1, c_0 = 0, c_L = 1, y_L = 1.
    # For i = 0..L-1, y_i = (p_i + c_i) % 10, and target_full[i] = y_i + y_{Lt-1-i} = y_i + y_{L-i}.
    # At i = 0: target_full[0] = y_0 + y_L = y_0 + 1!
    # At i >= 1: target_full[i] = y_i + y_{L-i} = (p_i + c_i)%10 + (p_{i-1} + c_{L-i})%10!
    # Notice: when we step i from 0 to m-1:
    # We carry s_in = y_{L-i} (starts at y_L = 1 at i=0), c_in = c_i (starts at 0), b_out = c_{L-i} (starts at c_L = 1).
    # At column i < m, choosing p_i, c_next = c_{i+1}, b_in = c_{L-1-i}:
    #   y_i = (p_i + c_in) % 10, must equal target_full[i] - s_in
    #   (p_i + c_in) // 10 == c_next
    #   (p_i + b_in) // 10 == b_out
    #   s_next = y_{L-1-i} = (p_i + b_in) % 10!
    # Meeting in the middle of L = Lt - 1:
    # - If L = 2m (so Lt = 2m+1 is ODD!):
    #   After placing i = 0..m-1, we have c_in = c_m, b_out = c_{L-m} = c_m, AND s_in = y_{L-m} = y_m!
    #   Wait: target_full[m] = y_m + y_m = 2 * s_in!
    #   AND c_in MUST EQUAL b_out!
    # - If L = 2m+1 (so Lt = 2m+2 is EVEN!):
    #   At i = m (the center column of L!), p_m is EVEN, and:
    #     y_m = (p_m + c_m) % 10
    #     (p_m + c_m) // 10 == c_{m+1} == b_out!
    #     AND target_full[m] = y_m + s_in = y_m + y_{m+1}!
    if Lt >= 2:
        L1 = Lt - 1
        m1 = L1 // 2
        odd1 = (L1 % 2 == 1)

        def dfs1(i, c_in, b_out, s_in, acc):
            if i == m1:
                if not odd1:
                    if c_in == b_out and 2 * s_in == target_full[m1]:
                        half = tuple(acc)
                        results.append(half + half[::-1])
                else:
                    t = target_full[m1]
                    y_mid = t - s_in
                    if 0 <= y_mid <= 9:
                        p = y_mid + 10 * b_out - c_in
                        p_min = 2 if m1 == 0 else 0
                        if p_min <= p <= 18 and p % 2 == 0 and (p + c_in) // 10 == b_out and (p + c_in) % 10 == y_mid:
                            half = tuple(acc) + (p,)
                            results.append(half + half[:-1][::-1])
                return
            t = target_full[i]
            y_lo = t - s_in
            if y_lo < 0 or y_lo > 9:
                return
            p_min = 1 if i == 0 else 0
            for c_next in (0, 1):
                p = y_lo + 10 * c_next - c_in
                if p < p_min or p > 18 or (p + c_in) // 10 != c_next:
                    continue
                for b_in in (0, 1):
                    if (p + b_in) // 10 != b_out:
                        continue
                    y_hi = (p + b_in) % 10
                    acc.append(p)
                    dfs1(i + 1, c_next, b_in, y_hi, acc)
                    acc.pop()

        dfs1(0, 0, 1, 1, [])

    return sorted(set(results))

# Quick self-test of full_exact_preds on n = 1..5000!
log("=== Self-test of full_exact_preds on n=1..5000 ===")
def pair_sums_int(n):
    ds = [int(c) for c in str(n)[::-1]]
    L = len(ds)
    return tuple(ds[i] + ds[L - 1 - i] for i in range(L))

def T_int(n):
    return n + int(str(n)[::-1])

errs = 0
for n in range(1, 5001):
    pn = pair_sums_int(n)
    pt = pair_sums_int(T_int(n))
    if full_step_ps(pn) != pt:
        errs += 1
        print("STEP ERR", n, pn, pt)
        break
    preds = full_exact_preds(pt)
    if pn not in preds:
        errs += 1
        print("PRED MISS", n, pn, pt)
        break
    for pr in preds:
        if full_step_ps(pr) != pt:
            errs += 1
            print("SOUNDNESS ERR", pr, pt)
            break
log(f"Self-test complete: errors = {errs}")

# ==============================================================================
# PART 1: Exhaustive Full-Length Exact Backward Ancestry of ALL Special Palindromes (L_y = 3..12)
# ==============================================================================
log("\n=== PART 1: Exhaustive Exact Full-Length Backward Trees for ALL Special y (L_y = 3..12) ===")
# Remember: Special y has p_0 = 11, p_i in {0, 11}, symmetric, and if L_y odd, p_mid = 0!
def gen_all_special_y(Ly):
    m = Ly // 2
    odd = (Ly % 2 == 1)
    res = []
    def dfs(acc):
        if len(acc) == m:
            if odd:
                half = tuple(acc) + (0,)
                res.append(half + half[:-1][::-1])
            else:
                half = tuple(acc)
                res.append(half + half[::-1])
            return
        for v in (0, 11):
            acc.append(v); dfs(acc); acc.pop()
    dfs([11])
    return res

def exact_first_hit_max_depth(y_ps):
    """
    Starting at y_ps (which is at depth 1 before z = T(y)),
    do exact backward BFS in full-length pair-sum space, STOPPING any node p that already
    maps to a palindrome (i.e. Free(p) or Special(p), meaning T(p) is already a palindrome,
    so p -> y -> z would NOT be a first-hit trajectory!).
    Wait: let's track BOTH:
      - strict_first_hit: stop expanding any node u (at depth >= 2) if T(u) is a palindrome
        (actually: if u is at depth d before z, its image v = T(u) is at depth d-1 >= 1 before z;
         if v is already a palindrome, that means u's child v was ALREADY a palindrome — i.e. u is Free or Special!)
      - unrestricted: do NOT stop at intermediate palindromes (just BFS until empty, since L shrinks or stays <= Ly!)
    Wait: can full-length backward BFS EVER have a cycle?
    NO! Because T(n) > n strictly for ALL n > 0! So every backward graph on full-length pair sums
    is 100% FINITE AND ACYCLIC! (Wait: let's double check: could two different integers n1, n2 with the same p
    form a cycle in p-space? Wait: T(n) depends only on p(n), so p(n) uniquely determines T(n) AND n + rev(n) > n,
    wait: T(n) = sum p_i 10^i is STRICTLY determined by p, AND if n1 has pair-sum p and T(n1) = n2,
    then sum p_i(n2) 10^i = T(n2) > n2 = T(n1) = sum p_i(n1) 10^i! So sum p_i 10^i STRICTLY INCREASES at every forward step!
    Therefore full-length pair-sum backward graph is ALWAYS FINITE AND ACYCLIC!)
    """
    # Depth 1 = y_ps (z = T(y) is depth 0)
    # First-hit BFS: expand u only if u is NOT already producing a palindrome (except y_ps itself at depth 1!)
    # Wait: if u is at depth d >= 2 and u has is_pal_ps(u) == True, then T(u) (at depth d-1 >= 1) IS A PALINDROME!
    # So u -> T(u) already hit a palindrome at step 1, BEFORE reaching z!
    # Therefore, a trajectory x_0 -> x_1 -> ... -> x_{d-1}=y -> x_d=z is a FIRST-HIT into z iff:
    #   NONE of x_1, ..., x_{d-1} is a palindrome, i.e., NONE of x_0, ..., x_{d-2} satisfies is_pal_ps!
    #   (Wait: x_0 itself also shouldn't be a palindrome if we forbid t=0 palindrome, or usually first-hit means t >= 1.)
    # So when expanding node v at depth d >= 1 (starting with y_ps at d=1):
    #   for each u in full_exact_preds(v):
    #     if d == 1: v = y_ps is NOT a palindrome (y_0=5, y_{L-1}=6!), wait: CAN y_ps be a palindrome?
    #     NO! Every y = T(x) with Special(y) has y_0=5, y_{L-1}=6, NEVER a palindrome!
    #     Wait: if d >= 2, v could be a palindrome iff is_pal_ps(u) is True!
    #     Wait: check! For any u, T(u) = v is a palindrome IFF is_pal_ps(u) is True!
    #     So v is a palindrome iff EVERY predecessor u of v has is_pal_ps(u) == True (actually T(u) depends only on u,
    #     so v IS a palindrome iff full_step_val(u) is a palindrome!).
    #     Wait: even simpler! To test if a node u's image v = T(u) is a palindrome, just check `is_pal_ps(u)`!
    #     If `is_pal_ps(u)` is True (and d >= 2), then v = T(u) IS a palindrome, so DO NOT include u in first-hit!
    #     Wait: at d = 1 (v = y_ps), u = x has T(x) = y; since y_0 = 5 != 6 = y_{L-1}, y is NEVER a palindrome, so is_pal_ps(x) is False!
    #     At d = 2 (v = x), u = w has T(w) = x; if is_pal_ps(w) is True, then x IS a palindrome (like x=154? No, 154 isn't; like x=77077!),
    #     so w -> x already hit a palindrome at x! Thus we filter out u whenever `is_pal_ps(u)` is True!

    # BFS 1: strict first-hit (no intermediate palindrome among x_1..x_{d-1})
    best_first = (1, y_ps, [y_ps])
    parent_f = {y_ps: None}
    q = [(y_ps, 1)]
    idx = 0
    nodes_f = 1
    while idx < len(q):
        v, d = q[idx]; idx += 1
        for u in full_exact_preds(v):
            if is_pal_ps(u):
                # T(u) = v is already a palindrome! (So u hits palindrome at step 1, not step d+1)
                continue
            if u not in parent_f:
                parent_f[u] = v
                nodes_f += 1
                nd = d + 1
                if nd > best_first[0]:
                    # reconstruct path
                    path = [u]
                    cur = v
                    while cur is not None:
                        path.append(cur)
                        cur = parent_f[cur]
                    best_first = (nd, u, path)
                q.append((u, nd))

    # BFS 2: unrestricted (allowing intermediate palindromes)
    best_any = (1, y_ps)
    seen_a = {y_ps}
    qa = [(y_ps, 1)]
    idx = 0
    while idx < len(qa):
        v, d = qa[idx]; idx += 1
        for u in full_exact_preds(v):
            if u not in seen_a:
                seen_a.add(u)
                nd = d + 1
                if nd > best_any[0]:
                    best_any = (nd, u)
                qa.append((u, nd))

    return best_first, best_any, nodes_f, len(seen_a)

for Ly in range(3, 13):
    ys = gen_all_special_y(Ly)
    max_f = (0, None, None)
    max_a = (0, None)
    tot_nodes_f = 0
    for y_ps in ys:
        bf, ba, nf, na = exact_first_hit_max_depth(y_ps)
        tot_nodes_f += nf
        if bf[0] > max_f[0]:
            max_f = bf
        if ba[0] > max_a[0]:
            max_a = ba
    # Compute z prefix of max_f's y_ps
    y_best = max_f[2][-1]
    c = 0
    z_digs = []
    for p in y_best:
        s = p + c
        z_digs.append(s % 10)
        c = s // 10
    z_digs.append(c)
    z_str = "".join(map(str, z_digs[::-1]))
    log(f"L_y={Ly:2d} (L_z={Ly+1:2d}, {len(ys):3d} Special y's): MAX FIRST-HIT DEPTH = {max_f[0]:2d} (z={z_str}, u={max_f[1]}) | max any = {max_a[0]:2d} | tot_nodes={tot_nodes_f}")
    if max_f[0] >= 6:
        log(f"   !!! DEPTH >= 6 FOUND !!! Full pair-sum path to z={z_str}:")
        for step_i, row in enumerate(max_f[2]):
            log(f"     step {step_i}: {row}")

# ==============================================================================
# PART 2: Targeted Exact Full-Length Backward Trees for 11110...01111 and 1210...0121 up to L_y = 20!
# ==============================================================================
log("\n=== PART 2: Exact Full-Length Backward Depth of 11110...01111 and 1210...0121 (L_y = 6..20) ===")
for family_name, make_y in [
    ("11110..01111", lambda L: tuple([11, 0, 11] + [0]*(L-6) + [11, 0, 11])),
    ("1210..0121",   lambda L: tuple([11, 11] + [0]*(L-4) + [11, 11])),
    ("11120..02111", lambda L: tuple([11, 0, 11, 11] + [0]*(L-8) + [11, 11, 0, 11])),
    ("12220..02221", lambda L: tuple([11, 11, 11, 11] + [0]*(L-8) + [11, 11, 11, 11])),
]:
    log(f"\nFamily {family_name}:")
    minL = 8 if "1112" in family_name or "1222" in family_name else (6 if "1111" in family_name else 5)
    for Ly in range(minL, 21):
        y_ps = make_y(Ly)
        # Safety cap on nodes in case it explodes at L=20
        best_f = (1, y_ps, [y_ps])
        parent_f = {y_ps: None}
        q = [(y_ps, 1)]
        idx = 0
        capped = False
        while idx < len(q):
            v, d = q[idx]; idx += 1
            for u in full_exact_preds(v):
                if is_pal_ps(u):
                    continue
                if u not in parent_f:
                    parent_f[u] = v
                    nd = d + 1
                    if nd > best_f[0]:
                        path = [u]
                        cur = v
                        while cur is not None:
                            path.append(cur); cur = parent_f[cur]
                        best_f = (nd, u, path)
                    q.append((u, nd))
                    if len(parent_f) >= 20000:
                        capped = True
                        break
            if capped:
                break
        status = f"CAPPED(20k) best_d={best_f[0]}" if capped else f"EXACT max_first_hit={best_f[0]}, nodes={len(parent_f)}"
        log(f"  L_y={Ly:2d}: {status} | deepest u={best_f[1][:6]}...")

log("DONE!")
