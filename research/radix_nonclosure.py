"""Direct integer and exact subsequence checks for the all-base construction."""

from collections import Counter
from math import gcd


def digits(n, base):
    """Return the digits in units-first order, retaining the original width."""
    result = []
    while n:
        n, x = divmod(n, base)
        result.append(x)
    return tuple(result)


def value(word, base):
    out = 0
    for x in word:
        out = base*out + x
    return out


def add(n, base):
    return n + value(digits(n, base), base)


def row(n, base):
    w = digits(n, base)
    return tuple(x+y for x, y in zip(w, w[::-1]))


def events(n, base):
    """Use the seven fields and the base-dependent end markers."""
    p = row(n, base)
    y = digits(add(n, base), base)
    c = [0]
    for i, x in enumerate(p):
        bit, d = divmod(x+c[-1], base)
        assert d == y[i]
        c.append(bit)
    w = len(p)
    g = c[-1]
    assert len(y) == w+g
    for i in range(w//2+1):
        h = y[w-i] if g else 0
        if i < w//2:
            symbol, high = p[i], c[w-1-i]
        else:
            symbol = 2*base + p[i]//2 if w % 2 else 2*base-1
            high = 2
        yield int(i == 0), g, c[i], c[w-i], h, symbol, high


def signature(word, k):
    """Multiply the noncommuting factors, truncating after degree k."""
    coeff = Counter({(): 1})
    for e in word:
        for pattern, count in tuple(coeff.items()):
            if len(pattern) < k:
                coeff[pattern+(e,)] += count
    return coeff


def pair(base, k, extra=0, block=None):
    """Return the two actual starting integers, with optional extra width."""
    assert base >= 2 and k >= 1 and extra >= 0
    m = base//2
    prefix = (1,) if base == 2 else (m, base, m-1)
    u = (0,)
    v = (0, 2, 0, 0) if base == 2 else (1, 0) if base <= 4 else (1,)
    if block is not None:
        assert block >= len(v)
        u += (0,)*(block-len(u))
        v += (0,)*(block-len(v))
    for _ in range(k):
        u, v = u+v, v+u
    assert len(u) == len(v)

    def realize(x):
        half = prefix + x + (0,)*(extra//2)
        leading = tuple((s+1)//2 for s in half)
        low = tuple(s//2 for s in half)
        middle = (0,)*(extra % 2)
        n = value(leading + middle + low[::-1], base)
        assert row(n, base) == half + middle + half[::-1]
        return n

    return realize(u), realize(v)


def verify(base, k, extra=0, block=None):
    a, b = pair(base, k, extra, block)
    initial = (a, b)
    assert a != b and len(digits(a, base)) == len(digits(b, base))
    words = [tuple(events(x, base)) for x in initial]
    sa, sb = (signature(word, k+1) for word in words)
    assert sa != sb
    assert all(len(w) == k+1 or sa[w] == sb[w] for w in sa.keys() | sb.keys())
    assert Counter(events(add(a, base), base)) != Counter(events(add(b, base), base))
    for i, grow in enumerate([0, 1, 0]):
        assert (max(row(a, base)) < base) == (i == 2)
        assert max(row(b, base)) >= base
        old = a, b
        a, b = add(a, base), add(b, base)
        for before, after in zip(old, (a, b)):
            assert len(digits(after, base)) == len(digits(before, base)) + grow
        da, db = digits(a, base), digits(b, base)
        assert (da == da[::-1]) == (i == 2)
        assert db != db[::-1]
    return initial


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable Python assertions')
    for base in (2, 3, 4, 5, 6, 10, 17):
        for k in (1, 2, 3, 4):
            for extra in (0, 1, 4):
                verify(base, k, extra)
        modulus = 7
        if gcd(base, modulus) == 1:
            a, b = verify(base, 3, extra=1, block=6)
            assert (a-b) % modulus == 0
        print('Base', base, 'verified through order four')
