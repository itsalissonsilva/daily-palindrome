"""Check the first-crossing copy bound and affine block identities."""
import argparse
import json
from fractions import Fraction as F
from math import gcd
from pathlib import Path


def interval(z):
    u = F(z-1, z+1)
    lo = sum(2*u**j/j for j in range(1, 240, 2))
    return lo, lo+2*u**241/(241*(1-u*u))


def scales():
    lo2, hi2 = interval(2)
    lo3, hi3 = interval(3)
    lo, hi = lo3/hi2, hi3/lo2
    mu = F(317, 200)
    assert hi < mu and lo2 > F(69, 100)
    p, q = 10439860591, 6586818670
    assert gcd(p, q) == 1 and 0 < p-q*hi < p-q*lo < F(15, 10**12)
    assert p-1 < q*lo
    gap = F(69, 100)*(1-q*F(15, 10**12))/q
    assert q/(3*gap) < 28*10**18
    B = 2*10**11
    a, b = 1193652440098, 753110839881
    assert gcd(a, b) == 1 and b > B
    assert max(abs(a-b*x) for x in (lo, hi)) < F(2, 10**13)
    gap = F(69, 100)*(1-B*F(2, 10**13))/b
    assert B/(3*gap)+1 < 2**77
    assert B < 2**38
    A = F(143, 10)*38
    assert mu**40*(A+1) + (mu**40-1)*A/(mu-1) < B
    assert mu**38*129 + (mu**38-1)*77/(mu-1) < p
    return {"first_crossing_bound": p, "split": B, "required_prefix": 130}


def step(n):
    return (3*n+1)//2 if n & 1 else n//2


def copies():
    # Work at 130 bits for both the prefix and all its continuations.
    N = 130
    M = 1 << N
    mask = M-1
    inv = [pow(3, -h, M) for h in range(N+1)]
    factor = [[]]
    for d in range(1, N+1):
        row = []
        for h in range(d+1):
            u = (inv[h] << d) & mask
            row.append((u * pow(1-u, -1, M)) & mask)
        factor.append(row)
    limit = 2**77
    fourth = fifth = 0
    candidates = set()
    for ell in range(2, 77):
        initial = [1]*ell+[0]
        for start in range(ell+1):
            fourth += 1
            block = initial[start:]
            bits = (initial+block*N)[:N]
            h, c = [0], [0]
            for pos, bit in enumerate(bits):
                ones = h[-1]+bit
                h.append(ones)
                c.append((c[-1]-(bit*inv[ones] << pos)) & mask)
            if c[N] < limit:
                candidates.add(c[N])
            for j in range(ell+2, N):
                x, t = c[j], h[j]
                fifth += j
                if x % (1 << j) >= limit:
                    continue
                for i in range(j):
                    y = (x+(x-c[i])*factor[j-i][t-h[i]]) & mask
                    if y < limit:
                        candidates.add(y)
    return {"fourth": fourth, "fifth": fifth, "candidates": sorted(candidates)}


def scan():
    rows = []
    encoded = set()
    for k in range(1, 15):
        constants = set()
        by_weight = {}
        first = exceptional = 0
        for n in range(1, 2**k+1):
            x = n
            c, a, h = 0, 1, 0
            before = True
            word = []
            for t in range(k):
                bit = x & 1
                word.append(bit)
                if bit:
                    h += 1
                    a *= 3
                    c = 3*c + 2**t
                x = step(x)
                if t+1 < k and a < 2**(t+1):
                    before = False
            assert (a*n + c) == x*2**k
            assert n % 2**k == (-c*pow(a, -1, 2**k)) % 2**k
            s = a + 2**k
            p1, p2 = s-c, s*s-c*c
            assert p1 and (p1, p2) not in encoded
            encoded.add((p1, p2))
            assert p2//p1 == s+c
            representative = -c*pow(s, -1, 2**s.bit_length()) % 2**s.bit_length()
            for d in word:
                assert representative % 2 == d
                representative = step(representative)
            assert (a, c) not in constants
            constants.add((a, c))
            by_weight.setdefault(h, []).append(c)
            if before and a < 2**k:
                first += 1
                threshold = c//(2**k-a)
                start = n+2**k if n == 1 else n
                exceptional += max(0, 1+(threshold-start)//2**k)
        for h, values in by_weight.items():
            assert len(set(v % 2**k for v in values)) == len(values)
            assert min(values) == 3**h-2**h
            assert max(values) == (3**h-2**h)*2**(k-h)
        assert not exceptional
        rows.append([k, len(constants), first, exceptional])
    return rows


def check_repeat():
    # Compare the modular formula with direct decoding of finite bits.
    for j in range(1, 10):
        M = 2**29
        for n in range(2**j):
            x = n
            bits, c, h = [], [0], [0]
            for t in range(j):
                bit = x % 2
                bits.append(bit)
                h.append(h[-1]+bit)
                c.append((c[-1] - bit*pow(3, -h[-1], M)*2**t) % M)
                x = step(x)
            for i in range(j):
                u = 2**(j-i)*pow(3, h[i]-h[j], M)
                y = (c[j]+(c[j]-c[i])*u*pow(1-u, -1, M)) % M
                expected = bits+bits[i:]*29
                for b in expected[:29]:
                    assert y % 2 == b
                    y = step(y)


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    check_repeat()
    results = {"constants": scales(), "words": scan(), "copies": copies()}
    assert not results["copies"]["candidates"]
    path = Path(__file__).with_name("results.json")
    raw = (json.dumps(results, sort_keys=True, indent=2)+"\n").encode()
    if parser.parse_args().write:
        path.write_bytes(raw)
    assert path.read_bytes() == raw
    print("Collatz block and copy checks passed")


if __name__ == "__main__":
    main()
