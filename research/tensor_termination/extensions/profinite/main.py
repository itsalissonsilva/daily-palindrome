"""Short hits in residue classes. Run with --check for a read-only replay."""

import argparse
import json
from math import gcd
from pathlib import Path


def split(b, M):
    m, k = M, 0
    while gcd(b, m) > 1:
        m //= gcd(b, m)
        k += 1
    return max(k, 1), m


def ceil_log(b, n):
    t, p = 0, 1
    while p < n:
        t, p = t + 1, p * b
    return t


def fourier_length(b, m):
    if m == 1:
        return 0
    t = ceil_log(b, m)
    r, a, c = 0, 3 * b * t, 1
    while a > c:
        a, c = 15 * a, 16 * c
        r += 1
    return 2 * r * t


def binary_switches(b, m):
    seen, u, n = {0}, 1, 0
    while len(seen) < m:
        seen |= {(x+u) % m for x in seen}
        n += 1
        u = (u*b*b) % m
    return n


def separated_words(b, m):
    """Shortest full residue support with nonadjacent nonzero digits."""
    off, on = {0: 0}, {}
    p, n = 1, 0
    while len(off.keys() | on.keys()) < m:
        nxt = {}
        for r, w in off.items():
            for d in range(1, b):
                nxt[(r+d*p) % m] = w+d*p
        off, on = off | on, nxt
        p *= b
        n += 1
    return n, off | on


def rev(n, b):
    v = 0
    while n:
        n, d = divmod(n, b)
        v = b*v+d
    return v


def weight(n, b):
    w = 0
    while n:
        n, d = divmod(n, b)
        w += d
    return w


def delay(n, b):
    for i in range(3):
        v = rev(n, b)
        if n == v:
            return i
        n += v
    return None


def witness(b, M, L, r, words):
    k, m = split(b, M)
    assert L//2 >= k+2+words[0]
    low = r % (b**k)
    growth = low % b == b-1
    n = low + b**(L-1)
    for i in range(1, L//2):
        partner = b-1 - (low//(b**i) % b)
        n += partner*b**(L-1-i)
    if growth and L % 2:
        n += (b//2)*b**(L//2)
    if not growth:
        for i in range(k+1, k+1+words[0]):
            n -= (b-1)*b**(L-1-i)
    wanted = ((r-n)*pow(b**(k+1), -1, m)) % m
    return n + b**(k+1)*words[1][wanted]


def digit_sum_witness(b, M, r):
    k, m = split(b, M)
    g = gcd(m, b-1)
    h = m//g
    low = r % (b**k)
    c = (r-1) % g + 1
    initial = weight(low, b) + 1 + (h-1)
    S = c
    while S < initial:
        S *= b
    need = S-initial
    high = k + 2*(h-1) + (need+b-2)//(b-1)
    n = low + b**high
    reps = {0: 0}
    for i in range(k, k+2*(h-1), 2):
        n += b**i
        diff = (b-1)*b**i
        reps.update({(a+diff) % m: v+diff for a, v in reps.items()})
    for i in range(k+2*(h-1), high):
        d = min(need, b-1)
        n += d*b**i
        need -= d
    assert need == 0 and len(reps) == h
    n += reps[(r-n) % m]
    assert weight(n, b) == S
    return n, high+1


def exact_profile(b, L, cap):
    """Maximum uncovered modulus-free threshold is not inferred from these rows."""
    hits = [n for n in range(b**(L-1), b**L) if delay(n, b) in (1, 2)]
    missed = [M for M in range(1, cap+1) if len({n % M for n in hits}) < M]
    return dict(base=b, width=L, nonpal_hits=len(hits), uncovered_moduli=missed)


def run():
    cases, total, exact = [], [0, 0, 0], []
    for b in range(2, 17):
        for M in range(1, 65):
            k, m = split(b, M)
            n = binary_switches(b, m)
            assert (n == m-1) == (m == 1 or (b*b) % m in (1, m-1))
            words = separated_words(b, m)
            assert words[0] <= min(max(0, 2*n-1), fourier_length(b, m))
            for r in range(M):
                for L in (2*(k+2+words[0]), 2*(k+2+words[0])+1):
                    x = witness(b, M, L, r, words)
                    assert b**(L-1) <= x < b**L and x % M == r
                    t = delay(x, b)
                    assert t == (2 if x % b == b-1 else 1)
                    total[t] += 1
                x, L = digit_sum_witness(b, M, r)
                assert x % M == r and b**(L-1) <= x < b**L
                assert 0 < weight(weight(x, b), b) < b
                total[0] += 1
        for m in range(1, 257):
            if gcd(b, m) != 1:
                continue
            n = binary_switches(b, m)
            assert (n == m-1) == (m == 1 or (b*b) % m in (1, m-1))
            N, _ = separated_words(b, m)
            assert N <= min(max(0, 2*n-1), fourier_length(b, m))
            cases.append((b, m, n, N))
    for b, limit in [(2, 14), (3, 9), (4, 7), (5, 6), (10, 4)]:
        for L in range(2, limit+1):
            p = exact_profile(b, L, 64)
            if b == 2:
                for k in range(1, 7):
                    assert (2**k not in p["uncovered_moduli"]) == (L//2 >= max(k, 2))
            exact.append(p)
    extrema = []
    for b in range(2, 17):
        rows = [(m, n, N) for a, m, n, N in cases if a == b]
        maxN = max(N for m, n, N in rows)
        extrema.append(dict(base=b, maximal_separated_length=maxN,
                            maximizers=[m for m, n, N in rows if N == maxN],
                            sharp_binary_switches=[m for m, n, N in rows if n == m-1 and m > 1]))
    return dict(coverage_cap=64, digit_sum_seeds=total[0], reverse_one=total[1],
                reverse_two=total[2], switch_cap=256, switch_pairs=len(cases),
                extrema=extrema, exact_profiles=exact,
                large_examples=[dict(base=b, m=m, fourier_length=fourier_length(b, m))
                                for b, m in [(2, 2**100-1), (10, 10**100-1)]])


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    data = run()
    content = (json.dumps(data, indent=2, sort_keys=True)+"\n").encode("utf-8")
    dst = Path(__file__).with_name("results.json")
    if args.check:
        assert dst.read_bytes() == content
    else:
        dst.write_bytes(content)
    print({k: v for k, v in data.items() if k not in ("exact_profiles", "extrema")})
    print(data["extrema"])


if __name__ == "__main__":
    main()
