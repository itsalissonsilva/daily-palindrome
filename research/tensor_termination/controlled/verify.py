"""Read-only replay. Run with python -B verify.py from any directory."""

from fractions import Fraction as F
from itertools import product, permutations
from math import prod
from pathlib import Path
import random
import json
import subprocess
import sys

from controllers import optimum, majority
from returns import examples

HERE = Path(__file__).resolve().parent


def T(n):
    return (3 * n + 1) // 2 if n % 2 else n // 2


def crossing(n, limit=10000):
    x, c, peak = n, 0, 0
    for k in range(1, limit + 1):
        c += 2 if x % 2 else -3
        peak = max(peak, c)
        x = T(x)
        if c < 0:
            assert x <= 8 or 2 * x**3 <= n**3
            return dict(start=n, steps=k, counter_peak=peak, end=x)
    raise AssertionError(n)


def halting():
    rows = []
    for k in range(2, 12):
        m = 3**(k-1)
        u, rem = divmod(2**m + 1, 3**k)
        assert rem == 0 and u % 2 and u % 3
        n = x = (2**k)*u - 1
        for i in range(k):
            assert x == 3**i * 2**(k-i) * u - 1 and x > 1 and x % 2
            x = T(x)
        assert x == 2**m and (x << k) > n * 3**k
        row = dict(k=k, m=m, bits=n.bit_length(), excess_bits=x.bit_length()-n.bit_length(),
                   stopping_time=k+m)
        if k < 6:
            row.update(start=n, peak=x)
        if k < 5:
            assert n == [3, 151, 26512143][k-2]
        rows.append(row)
        # All subsequent steps on this power of two are shifts.
        assert x >> m == 1 and x >> (m-1) == 2
    return rows


def pairs():
    counts = []
    for k in range(11):
        actions, traces = set(), set()
        for r in range(2**k):
            x, z, bits = r, r + 2**k, []
            for _ in range(k):
                assert x % 2 == z % 2
                bits.append(x % 2)
                x, z = T(x), T(z)
            assert z-x == 3**sum(bits)
            actions.add((z-x, x))
            traces.add(tuple(bits))
        assert len(traces) == 2**k
        counts.append(len(actions))
    assert counts[-1] == 438
    return counts


def residue_traces():
    check = 0
    for m in range(2, 19, 2):
        words = {(r,) for r in range(m)}
        for k in range(1, 9):
            words = {w + ((T(w[-1])+b) % m,) for w in words for b in (0, m//2)}
            brute = set()
            for x in range((2**k)*m):
                trace = [x % m]
                for _ in range(k):
                    x = T(x)
                    trace.append(x % m)
                brute.add(tuple(trace))
            assert words == brute and len(words) == (2**k)*m
            check += len(words)
    return check


def gluing():
    rng = random.Random(3411)
    total = 0
    for q in range(2, 9):
        for _ in range(120):
            coeff = [rng.randrange(1, 18) for _ in range(4)]
            shifts = [rng.randrange(-30, 31) for _ in coeff]
            A, r = prod(coeff), 0
            while q**r <= 2*A*(3+max(map(abs, shifts))):
                r += 1
            n, blocks = 100, []
            for _ in range(5):
                k = rng.randrange(1, 13)
                cell = rng.randrange(A * q**k)
                word = (2*cell+1)*q**r//(2*A)
                n = n*q**(k+r)+word
                blocks.append((cell, k))
            for a, b in zip(coeff, shifts):
                x = a*n + b
                for cell, k in reversed(blocks):
                    x, word = divmod(x, q**(k+r))
                    assert word//q**r == (a*cell//A) % q**k
                    total += 1
                assert x > 0
    return total


def action(word, exponent, q, s, passive=False):
    out = []
    for j, d in enumerate(word):
        if j == 0 and passive:
            out.append(d)
            continue
        exponent, y = divmod(d + exponent, q)
        out.append(y)
        exponent *= s
    return tuple(out)


def clocks():
    counts = []
    for q, s, passive in [(2, 1, False), (2, -1, False), (3, 1, True),
                          (3, -1, False), (3, 2, False)]:
        count = 0
        for L in range(5 if q == 3 else 7):
            for word in product(range(q), repeat=L):
                ex = word
                for t in range(q**max(0, L-int(passive))):
                    a, h, v, out = 0, 1, t, []
                    for j, d in enumerate(word):
                        if passive and j == 0:
                            out.append(d)
                            continue
                        v, z = divmod(v, q)
                        c, b = divmod(a+h*z+d, q)
                        out.append(b)
                        a, h = s*c, s*h
                    assert not v and tuple(out) == ex
                    assert h == s**max(0, L-int(passive))
                    if abs(s) == 1:
                        assert abs(a) <= 1
                    count += 1
                    ex = action(ex, 1, q, s, passive)
                    assert ex != word or t+1 == q**max(0, L-int(passive))
                assert ex == word
        counts.append(dict(q=q, S=s, fixed_first_digit=passive, pairs=count))
    return counts


def determinant(a):
    n = len(a)
    return sum((-1)**sum(left > right for i, left in enumerate(perm) for right in perm[i+1:])
               * prod(a[i][j] for i, j in enumerate(perm))
               for perm in permutations(range(n)))


def raw_best(t):
    """All complete tables up to renaming live states. Accept=t, reject=t+1."""
    best, visited, passing = F(0), 0, 0

    def tables(row, used):
        if len(row) == 2*t:
            if used == t:
                yield row
            return
        if len(row) >= 2*used:
            return
        for dest in [*range(min(used+1, t)), t, t+1]:
            yield from tables(row+(dest,), max(used, dest+1) if dest < t else used)

    for table in tables((), 1):
        productive = {t}
        for _ in range(t):
            productive |= {i for i in range(t) if table[2*i] in productive
                           or table[2*i+1] in productive}
        if len(productive) != t+1:
            continue
        visited += 1
        # Explore simple paths, rejecting an expanding loop or unsafe accept.
        def unsafe(i, seen, h=0, k=0):
            if i > t:
                return False
            if i == t:
                return 3**h >= 2**k
            if i in seen:
                a, b = seen[i]
                return 3**(h-a) >= 2**(k-b)
            extra = {**seen, i: (h, k)}
            return any(unsafe(table[2*i+d], extra, h+d, k+1) for d in (0, 1))
        # Check cycles from every root, even when only a path from 0
        # intersects the cycle before reaching its preferred start.
        if unsafe(0, {}):
            continue
        bad = False
        for i in range(t):
            layer = {i: 0}
            for k in range(1, t+1):
                new = {}
                for u, h in layer.items():
                    for d in (0, 1):
                        v = table[2*u+d]
                        if v < t:
                            new[v] = max(new.get(v, -1), h+d)
                if i in new and 3**new[i] >= 2**k:
                    bad = True
                    break
                layer = new
            if bad:
                break
        if bad:
            continue
        passing += 1
        matrix = [[2*int(i == j)-table[2*i:2*i+2].count(j)
                   for j in range(t)] for i in range(t)]
        rhs = [table[2*i:2*i+2].count(t) for i in range(t)]
        den = determinant(matrix)
        for i in range(t):
            matrix[i][0] = rhs[i]
        best = max(best, F(determinant(matrix), den))
    return dict(states=t+2, productive=visited, safe=passing, density=str(best))


def report():
    rows = list(optimum(14))
    direct = [raw_best(t) for t in range(1, 5)]
    assert all(row["density"] == direct[i]["density"] for i, row in enumerate(rows[:4]))
    assert rows[-1]["density"] == "67/69"
    for x in range(1, 50001):
        crossing(x)
    return dict(controllers=rows, independent=direct, synthesized=examples(),
                counter_samples=[crossing(x) for x in (7, 9, 27, 871, 6171, 77031, 837799)],
                counter_range=[1, 50000],
                truncated_density={str(b): majority(b) for b in (1, 3, 6, 10, 20, 32, 64)},
                clocks=clocks(), glued_blocks=gluing(), feasible_traces=residue_traces(),
                halting_excursions=halting(), residual_counts=pairs())


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    raw = (json.dumps(report(), indent=2, sort_keys=True) + "\n").encode()
    assert raw == (HERE / "results.json").read_bytes()
    print("Controllers, coordinates, digit buffers and classical examples passed", flush=True)
    for folder in ("affine", "scans", "boundary"):
        subprocess.run([sys.executable, "-B", str(HERE / folder / "check.py")],
                       cwd=HERE, check=True)
