"""Short exact ranks for the shortcut Collatz graph with leading markers.

Only rows with fewer than t paired letters have to be inspected. The line
basis for longer prefixes is proved in TEMPORAL_AFFINE.md.
"""
from fractions import Fraction
from itertools import product


def step(n):
    return (3 * n + 1) // 2 if n % 2 else n // 2


def affine_tail(bits):
    a, b, q = 1, 0, 1
    for odd in bits:
        if odd:
            a, b = 3 * a, 3 * b + q
        q *= 2
    return a, b


def corrections(t):
    """Aggregate deleted points by prefix row, now in tail coordinates."""
    points = {}
    for n in range(1, 2 ** (t - 1) + 1):
        z = n
        hit = False
        for _ in range(t):
            hit |= z == 1
            z = step(z)
        if not hit:
            continue
        for m in range(min(n.bit_length(), z.bit_length())):
            u, x = divmod(n, 2**m)
            v, y = divmod(z, 2**m)
            assert m < t
            points.setdefault((m, x, y), {})['point', u, v] = -1
    return points


def adjoin(basis, row):
    v = {k: Fraction(c) for k, c in row.items() if c}
    while v:
        k = min(v)
        d = v[k]
        if k not in basis:
            basis[k] = {i: x / d for i, x in v.items()}
            return
        for i, x in basis[k].items():
            v[i] = v.get(i, 0) - d * x
            if not v[i]:
                del v[i]


def ranks(t):
    base = (t + 1) * (2**t - 1) + (3 ** (t + 1) - 1) // 2
    points = corrections(t)
    full, killed = {}, {}
    for m in range(t):
        ell = t - m
        tails = [affine_tail(w) for w in product((0, 1), repeat=ell)]
        for x in range(2**m):
            a, c = 1, x
            for _ in range(m):
                a *= 3 if c % 2 else 1
                c = step(c)
            assert 0 <= c < a
            for y in range(2**m):
                v = {}
                for aa, b in tails:
                    d = aa * c + b - (2**ell) * y
                    assert d >= 1 - 2**t
                    if d >= aa * a:
                        key = 'line', aa * a, d
                        assert key not in v
                        v[key] = 1
                adjoin(full, v)
                adjoin(killed, v | points.get((m, x, y), {}))
    return base, base + len(full), base + len(killed)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    expected = ((6, 6, 7), (22, 22, 24), (68, 69, 70), (196, 199, 199))
    for t, want in enumerate(expected, 1):
        actual = ranks(t)
        assert actual == want
        print(t, *actual)
