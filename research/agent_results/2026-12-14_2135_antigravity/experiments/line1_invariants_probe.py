"""Line 1: Inductive invariants — separation of t=23 collision, multi-step/arbitrary-M
window obstructions, carry-count/digit-sum collisions, and closure counterexamples.
"""
import json
import math
import os

RUN_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def step(n: int) -> int:
    return n + int(str(n)[::-1])


def is_pal(n: int) -> bool:
    s = str(n)
    return s == s[::-1]


def digits_lsd(n: int) -> list[int]:
    return [int(c) for c in str(n)][::-1]


def pairs_lsd(n: int) -> list[int]:
    d = digits_lsd(n)
    L = len(d)
    return [d[i] + d[L - 1 - i] for i in range(L)]


def carries(n: int) -> list[int]:
    ps = pairs_lsd(n)
    c = [0]
    for p in ps:
        c.append((p + c[-1]) // 10)
    return c


def obs_full(n: int, k: int = 4, M: int = 99) -> dict:
    s = str(n)
    cs = carries(n)
    ps = pairs_lsd(n)
    return {
        "len": len(s),
        "top_k": s[:k],
        "bot_k": s[-k:],
        "mod_M": n % M,
        "digit_sum": sum(int(c) for c in s),
        "carry_count": sum(cs),
        "overflow": cs[-1],
        "lo_carries_k": cs[: k + 1],
        "hi_carries_k": cs[-(k + 1) :],
        "gen_count": sum(1 for p in ps if p >= 10),
        "non011_count": sum(1 for p in ps if p not in (0, 11)),
    }


print("=== LINE 1.1: EXACT ANATOMY OF t=23 TWO-OBSERVATION COLLISION ===")
x = 196
orbit196 = [x]
for _ in range(3000):
    x = step(x)
    orbit196.append(x)

x23 = orbit196[23]
z23 = 900502875998
for step_idx, (a, b) in enumerate([(x23, z23), (step(x23), step(z23))]):
    oa, ob = obs_full(a, 4, 99), obs_full(b, 4, 99)
    print(f"Observation {step_idx} (a={a}, b={b}):")
    for key in oa:
        eq = "MATCH" if oa[key] == ob[key] else "DIFF "
        print(f"  {eq} {key:14s}: a={oa[key]}  |  b={ob[key]}")

# Check if we can match k=4 AND step-1 carry_count AND step-2 carry_count? No, step-2 of z23 MUST be carry-free (0 carries) to hit carry-free pal!
# Wait: what if z23 hits a palindrome at step d >= 3 instead of step 2?!
print("\n=== LINE 1.2: MULTI-STEP (m=2,3,4,5) WINDOW + MOD-99 + CARRY-COUNT COLLISIONS ===")
# Idea: Find t along 196 orbit where x_t, x_{t+1}, ..., x_{t+m-1} have carry-blocking outer barriers,
# and x_{t+m-1} has outer k pair sums < 10 (OR where we find a non-Lychrel z matching m consecutive observations!).
# First test: For m=1, what is the max k in t <= 3000 with outer k pair sums < 10?
best_k_by_t = []
for t in range(3001):
    s = str(orbit196[t])
    L = len(s)
    k = 0
    while 2 * (k + 1) + 4 <= L and int(s[k]) + int(s[-1 - k]) < 10:
        k += 1
    if k >= 8:
        best_k_by_t.append((k, t, L))
best_k_by_t.sort(reverse=True)
print("Top 10 carry-free outer window widths (k, t, L) on 196 orbit (t<=3000):")
for item in best_k_by_t[:10]:
    print(" ", item)


def build_general_M_collision(n: int, k: int, M: int) -> int | None:
    """Construct non-palindromic z with same length, top-k, bottom-k, z == n (mod M),
    and T(z) a carry-free palindrome, whenever outer k pair sums of n are < 10.
    Works for ANY modulus M >= 1 as long as k >= max(v2(M), v5(M)) and L >= 2k + 2h.
    """
    s = str(n)
    L = len(s)
    if any(int(s[i]) + int(s[-1 - i]) >= 10 for i in range(k)):
        return None
    # Split M = 2^a * 5^b * Mp
    Mp = M
    v2 = 0
    while Mp % 2 == 0:
        Mp //= 2
        v2 += 1
    v5 = 0
    while Mp % 5 == 0:
        Mp //= 5
        v5 += 1
    if k < max(v2, v5):
        return None
    h = 1 if Mp == 1 else len(str(Mp - 1))
    if L < 2 * k + 2 * h:
        return None
    base = int(s[:k] + "0" * (L - 2 * k) + s[-k:])
    if Mp == 1:
        u = 0
    else:
        u = ((n - base) * pow(10, -k, Mp)) % Mp
    z = base + u * (10**k)
    # If z happens to be a palindrome (only possible if u==0 and outer is symmetric), perturb a single middle digit if room
    if is_pal(z) and Mp == 1 and L >= 2 * k + 2:
        z = base + 10**k
    assert len(str(z)) == L
    assert str(z)[:k] == s[:k] and str(z)[-k:] == s[-k:]
    assert z % M == n % M
    assert is_pal(step(z))
    return z


print("\nTesting universal arbitrary-modulus 1-step collision theorem at t=1429 (k=14, L=593):")
x1429 = orbit196[1429]
for M in [99, 999, 1001, 9999, 100000, 999999, 123456789, 2**10 * 5**8 * 99991]:
    z = build_general_M_collision(x1429, 14, M)
    print(f"  M={M:14d}: constructed={z is not None}, pal(z)={is_pal(z) if z else None}, pal(T(z))={is_pal(step(z)) if z else None}")

# Now test MULTI-STEP (m = 2, 3, 4) collisions!
# Strategy for m-step collision:
# At time t, suppose we modify ONLY the middle digits of x_t (indices [B .. L-1-B] where B >= k + m + 2)
# so that for steps 0, 1, ..., m-1, the outer k digits + lengths + residues mod 99 MATCH x_{t+j},
# AND at step m, T^m(z) IS A PALINDROME!
# Even simpler: search backward from a carry-free target at t + m - 1, OR test small middle tweaks at t where
# x_{t+m-1} has outer k pair sums < 10 and L is modest (e.g. L = 12..30)!
print("\n=== LINE 1.3: SEARCH FOR m=2 (k>=5) AND m=3,4 (k>=4) COLLISIONS ON 196 ORBIT ===")
# First check all t <= 200 where x_{t+1} has outer k >= 5 pair sums < 10, or x_{t+2} has outer k >= 4 pair sums < 10!
# Better yet: directly construct a 2-step collision with LARGER k (k = 5, 6, 7, 8...)!
# How did t=23 work? Look at t=23:
#   x23 = 9005 4445 5998 (L=12, outer k=4)
#   x24 = 1800 09890 1007 (L=13, outer k=4, pair sums [8, 8, 0, 1, ...])
# Notice: if we replace the middle of x_t with a block so that after 1 step its pair sums are ALL < 10!
# When does a middle block M of x_t (facing its own reverse rev(M), with known incoming low carry c_lo and high carry c_hi
# from the unchanged outer K digits!) produce a middle of T(z) whose pair sums are ALL < 10?!
# EASY! Just pick a small/simple symmetric middle (e.g. all digits 0, 1, 2, 3, 4) so that:
#   1) its outgoing carries match x_t's carries at the inner boundary (so the outer K digits of T(z) are 100% UNCHANGED!),
#   2) z == x_t (mod 99) (2 digits suffice!),
#   3) the middle of T(z) has all pair sums <= 9 (so T(T(z)) is a carry-free palindrome!!)!
# WAIT A SECOND! THAT WORKS FOR ARBITRARY k AND ARBITRARY L WHENEVER x_{t+1} HAS OUTER k PAIR SUMS < 10!

def try_2step_collision(n: int, k: int, M: int = 99):
    """Given n = x_t such that T(n) has outer k pair sums < 10, construct z matching (len, top-k, bot-k, mod M)
    on BOTH step 0 and step 1, with T(T(z)) a carry-free palindrome!
    We keep K outer digits of n untouched (with K >= k + 1 so outer k digits of T(z) only depend on outer K of z
    plus the single carry entering the high K digits!).
    """
    n1 = step(n)
    s0, s1 = str(n), str(n1)
    L0, L1 = len(s0), len(s1)
    g0 = L1 - L0  # 0 or 1
    # Check outer k pair sums of n1 are all < 10
    if any(int(s1[i]) + int(s1[-1 - i]) >= 10 for i in range(k)):
        return None
    # Keep K = k + g0 outer digits? Actually let's test K = k, k+1, k+2
    # We need exact carries at boundaries of the kept outer K digits:
    # Low digits 0..K-1 of z equal low digits of n -> their carry out c_K is IDENTICAL to n's c_K!
    # High digits L0-K..L0-1 of z equal high digits of n -> if incoming carry into L0-K equals n's carry c_{L0-K},
    # then ALL high digits L0-K..L0-1 (and overflow g0!) of T(z) are IDENTICAL to T(n)!!
    # So we just need an interior word W of length Wlen = L0 - 2K such that:
    #   (a) z = s0[:K] + W + s0[-K:] has z == n (mod M)
    #   (b) in z + rev(z), carry entering column L0-K equals c_{L0-K}(n)
    #   (c) in T(z), all interior pair sums (columns k .. L1-1-k) are <= 9!
    cs0 = carries(n)
    for K in range(k, min(k + 4, L0 // 2 - 2)):
        Wlen = L0 - 2 * K
        if Wlen < 4:
            continue
        c_lo_in = cs0[K]           # carry entering low end of W (column K)
        c_hi_need = cs0[L0 - K]    # carry required to exit high end of W (column L0-K)
        # If Wlen is small or large, put zeros in the interior of W except:
        # - near low end of W (2 digits for mod 99, facing zeros at high end of W -> pair sums <= 9!)
        # - at the very high end of W (1 pair of digits at index L0-K-1 to force c_hi_need if c_hi_need == 1!)
        # Wait: if c_hi_need == 1, column L0-K-1 must generate carry 1 (p_{K} >= 10), which mirrors column K!
        # Wait: if K == k, column K is column k of T(z) (or k+1 if g0==1)! If p_K >= 10, column K gives y_K = (p_K + c_lo_in)%10
        # and high column L0-K-1 gives y_{L0-K-1} = (p_K + c_{L0-K-1})%10! If p_K = 10 or 11, y_K + y_{L0-K-1} <= 3 < 10!!
        # OH!! p_K = 10 gives y_K in {0,1} and y_{L0-K-1} in {0,1} AND forces carry 1!!
        # Let's test setting symmetric pair sums in the interior:
        # Column K (mirror L0-K-1): choose pair sum p_K = 10 if c_hi_need == 1 else 0 (so y_K, y_{L0-K-1} <= 2!).
        # WAIT: if g0 == 1, column K's low digit y_K pairs with y_{L0-K} (which is the innermost KEPT high digit of n1!).
        # That's why choosing K = k + 1 or checking p_K in {10, 11, 12} (or 0, 1, 2) easily keeps pair sums <= 9!
        # Let's do a tiny clean search over p_K (and p_{K+1} if needed) + 2-digit mod-99 block inside zeros!
        if Wlen < 6:
            continue
        # Place the 2-digit mod-99 block at columns K+2, K+3 (low side), facing 0,0 on high side -> pair sums are the 2 digits d1, d2!
        # Wait: in T(z), if we put digits in [0..4] at K+2, K+3, no wait: mod 99 needs 0..98 (digits up to 9),
        # so in T(z) those digits are d1, d2 (at low side) and 0, 0 (at high side) -> their pair sums in T(z) are d1+0 <= 9 and d2+0 <= 9!!
        # WAIT A SECOND!! EVEN IF d1=9, d2=8, facing 0,0 gives digits 9,8 on low side and 0,0 on high side -> pair sums 9+0=9, 8+0=8 STILL <= 9!!
        # Wait: what if d1+c or d2+c overflows?! Only if carry enters K+2!
        # If column K+1 has pair sum 0, it ABSORBS any carry from column K, so carry into K+2 is 0!!
        # Let's check!
        for pK in ([10, 11, 12, 13, 14] if c_hi_need == 1 else [0, 1, 2, 3]):
            # Split pK = d_lo + d_hi (with d_lo at col K, d_hi at col L0-1-K)
            d_lo = min(9, pK)
            d_hi = pK - d_lo
            # Construct base digits (MSB-first string)
            # Low index i corresponds to string index L0 - 1 - i
            arr = list(s0)
            for idx in range(K, L0 - K):
                arr[L0 - 1 - idx] = "0"
            arr[L0 - 1 - K] = str(d_lo)
            arr[L0 - 1 - (L0 - 1 - K)] = str(d_hi)  # index K in string
            base = int("".join(arr))
            # Now put u in 0..98 at columns K+2, K+3 (low indices K+2, K+3)
            # Check M=99: 10^(K+2) invertible mod 99
            if math.gcd(10, M) == 1:
                h = len(str(M - 1))
                if 2 * K + 2 * (2 + h) > L0:
                    continue
                u = ((n - base) * pow(10, -(K + 2), M)) % M
                z = base + u * (10 ** (K + 2))
                z1 = step(z)
                if (
                    len(str(z)) == L0
                    and len(str(z1)) == L1
                    and str(z)[:k] == s0[:k]
                    and str(z)[-k:] == s0[-k:]
                    and str(z1)[:k] == s1[:k]
                    and str(z1)[-k:] == s1[-k:]
                    and z % M == n % M
                    and z1 % M == n1 % M
                    and not is_pal(z)
                    and not is_pal(z1)
                    and is_pal(step(z1))
                ):
                    return (K, pK, z, z1, step(z1))
    return None


best_2step = []
for t in range(1, 2000):
    s1 = str(orbit196[t + 1])
    L1 = len(s1)
    kmax = 0
    while 2 * (kmax + 1) + 12 <= L1 and int(s1[kmax]) + int(s1[-1 - kmax]) < 10:
        kmax += 1
    if kmax >= 5:
        res = try_2step_collision(orbit196[t], kmax, 99)
        if res is not None:
            best_2step.append((kmax, t, len(str(orbit196[t])), res[0], res[1]))
best_2step.sort(reverse=True)
print(f"Found {len(best_2step)} 2-step (m=2) collisions with k >= 5 on 196 orbit (t<2000)!")
print("Top 10 (k, t, L_t, K_kept, pK):")
for item in best_2step[:10]:
    print(" ", item)

# Also check if we can build a 3-step (m=3) or 4-step (m=4) collision!
# For m=3: keep K = k + 2 outer digits of x_t, so outer k digits of x_t, x_{t+1}, x_{t+2} are matched,
# and check if x_{t+2} has outer k pair sums < 10!
# Wait: for m=3, we need the middle of z to match TWO high carries (c_{L0-K}(x_t) at step 0, and c_{L1-K1}(x_{t+1}) at step 1),
# AND after step 1 have all interior pair sums small enough that after step 2 all interior pair sums are <= 9!
# Let's check for m=3 directly at small L (e.g. t=10..500) with k=4..10!
found_3step = []
for t in range(10, 1500):
    x0, x1, x2 = orbit196[t], orbit196[t + 1], orbit196[t + 2]
    s0, s1, s2 = str(x0), str(x1), str(x2)
    L0, L1, L2 = len(s0), len(s1), len(s2)
    k = 4
    if L0 < 24 or any(int(s2[i]) + int(s2[-1 - i]) >= 10 for i in range(k)):
        continue
    # Try keeping K = 6..8 outer digits of x0, zeroing interior, setting boundary pair sums p_K, p_{K+1}, and mod-99 block
    cs0 = carries(x0)
    cs1 = carries(x1)
    K = 6
    if L0 < 2 * K + 10:
        continue
    c0_need = cs0[L0 - K]
    # Try pK in 0..18 that gives c0_need, and p_{K+1} in 0..18
    hit = None
    for pK in range(19):
        if (pK + 0) // 10 != c0_need:
            continue
        for pK1 in (0, 1, 2, 10, 11, 12):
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
            z1 = step(z0)
            if len(str(z1)) != L1 or str(z1)[:k] != s1[:k] or str(z1)[-k:] != s1[-k:]:
                continue
            z2 = step(z1)
            if len(str(z2)) != L2 or str(z2)[:k] != s2[:k] or str(z2)[-k:] != s2[-k:]:
                continue
            z3 = step(z2)
            if not is_pal(z0) and not is_pal(z1) and not is_pal(z2) and is_pal(z3):
                hit = (t, L0, K, pK, pK1, z0)
                break
        if hit:
            break
    if hit:
        found_3step.append(hit)
        if len(found_3step) >= 5:
            break

print(f"\nFound {len(found_3step)} 3-step (m=3, k=4, mod 99) collisions on 196 orbit!")
for h in found_3step:
    t, L0, K, pK, pK1, z0 = h
    print(f"  t={t}, L0={L0}, K={K}, pK={pK}, pK1={pK1}, z0_len={len(str(z0))}")

# Also test: Can we get a 4-step (m=4) or 5-step (m=5) collision?!
# Wait: EVEN BETTER — what about CLOSURE-based collision (z matches x_t on m steps AND hits a palindrome at SOME d >= m)?!
# Notice if z matches x_t on m steps with ALL zeros in the deep interior, what happens when we iterate z for 30 steps?
found_m_step = {}
for m in (3, 4, 5, 6):
    found_m_step[m] = None
    for t in range(15, 600):
        xs = [orbit196[t + j] for j in range(m)]
        ss = [str(v) for v in xs]
        L0 = len(ss[0])
        k = 4
        K = k + m + 2
        if L0 < 2 * K + 8:
            continue
        # Zero the deep interior [K .. L0-1-K] except a 2-digit mod-99 fixer at K+1!
        # Check if outer k digits match for all m steps AND z eventually hits a palindrome within 40 steps!
        arr = list(ss[0])
        for idx in range(K, L0 - K):
            arr[L0 - 1 - idx] = "0"
        base = int("".join(arr))
        u = ((xs[0] - base) * pow(10, -(K + 1), 99)) % 99
        z = base + u * (10 ** (K + 1))
        # Check m observations match
        zs = [z]
        ok = True
        for j in range(m):
            cur = zs[-1]
            sc = str(cur)
            if len(sc) != len(ss[j]) or sc[:k] != ss[j][:k] or sc[-k:] != ss[j][-k:] or cur % 99 != xs[j] % 99 or is_pal(cur):
                ok = False
                break
            if j + 1 < m:
                zs.append(step(cur))
        if not ok:
            continue
        # Now iterate up to 40 steps to see if z hits a palindrome!
        cur = zs[-1]
        for d in range(m, 45):
            cur = step(cur)
            if is_pal(cur):
                found_m_step[m] = (t, L0, K, d, z)
                break
        if found_m_step[m]:
            break
print("\nClosure-based m-step (k=4, mod 99) collisions (matching m consecutive observations, hitting palindrome at step d):")
for m, val in found_m_step.items():
    if val:
        t, L0, K, d, z = val
        print(f"  m={m}: FOUND at t={t}, L0={L0}, K={K}, hits pal at step d={d}!")
    else:
        print(f"  m={m}: none found with naive zero-interior in t<600")
