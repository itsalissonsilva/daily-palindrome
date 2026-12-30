"""Finite experiments for the energy reduction. No floating point or state writes.

python -B research/energy_tail.py --through 100000   (NumPy for the long run)
"""
import argparse
from collections import Counter
from itertools import product


def step(n):
    return n + int(str(n)[::-1])


def pairs(n):
    d = list(map(int, str(n)))
    return [a + b for a, b in zip(d, reversed(d))]


def moments(n):
    p = pairs(n)
    return sum(p), sum(a*a for a in p)


def collision():
    x = 196
    for _ in range(544):
        x = step(x)
    d = list(str(x))
    for i, j in [(43, 79), (67, 103), (12, 48)]:
        d[i], d[j] = d[j], d[i]
        d[-1-i], d[-1-j] = d[-1-j], d[-1-i]
    z = int("".join(d))
    assert x != z and len(d) == 236
    assert str(x)[:12] == str(z)[:12] and str(x)[-12:] == str(z)[-12:]
    assert all(sorted(str(x)[r::36]) == sorted(str(z)[r::36]) for r in range(36))
    assert sorted(pairs(x)) == sorted(pairs(z))
    assert (x-z) % (10**36-1) == 0
    assert moments(x) == moments(z) == (2060, 23732)
    assert moments(step(x)) == (1816, 17220)
    assert moments(step(z)) == (1762, 15766)
    assert len(str(step(x))) == len(str(step(z))) == 237
    return x, z


def lifted_collision():
    """Two genuine consecutive inputs with the same summaries as steps 543 and 544."""
    x = 196
    for _ in range(543):
        x = step(x)
    d = list(str(x))
    for a, b, width in [(44, 80, 20), (79, 103, 6), (70, 82, 5)]:
        for i, j in zip(range(a, a+width), range(b, b+width)):
            d[i], d[j] = d[j], d[i]
            d[-1-i], d[-1-j] = d[-1-j], d[-1-i]
    z = int("".join(d))
    for u, v in ((x, z), (step(x), step(z))):
        assert u != v and len(str(u)) == len(str(v)) == 236
        assert str(u)[:12] == str(v)[:12] and str(u)[-12:] == str(v)[-12:]
        assert (u-v) % (10**12 - 1) == 0
        for r in range(12):
            assert sorted(str(u)[r::12]) == sorted(str(v)[r::12])
            assert sorted(pairs(u)[r::12]) == sorted(pairs(v)[r::12])
    def gap(n):
        s, q = moments(n)
        return q - 9*s
    assert [gap(x), gap(step(x)), gap(step(step(x)))] == [5220, 5192, 876]
    assert [gap(z), gap(step(z)), gap(step(step(z)))] == [5220, 5192, -8]
    return x, z


def choices(p, prev):
    if prev == 9:
        return p % 10, (p+1) % 10
    return ((p + int(prev > 9)) % 10,)


def cost(a, b):
    return (a+b)*(a+b-9)


def local_bounds(p):
    """Conservative bounds using only the preceding column to infer each carry."""
    ds = [choices(x, prev) for x, prev in zip(p, [0]+p)]
    def score(d):
        return sum(min(cost(a,b) for a,b in product(u,v)) for u,v in zip(d, reversed(d)))
    return score(ds), score(ds + [(1,)])


def triple_collision():
    """The same local evidence at t=401 can lead to a negative gap five steps later."""
    x = 196
    for _ in range(401):
        x = step(x)
    d = list(str(x))
    for a, b in [(47, 73), (77, 82), (41, 59), (51, 64), (14, 75)]:
        for start, stop in [(a, b + 1), (len(d)-1-b, len(d)-a)]:
            d[start:stop] = d[start:stop][::-1]
    d[35], d[-36] = d[-36], d[35]
    z = int("".join(d))
    assert x != z and len(str(z)) == len(str(x)) == 178
    assert x % 99 == z % 99 == 44
    assert str(x)[:14] == str(z)[:14] and str(x)[-14:] == str(z)[-14:]
    assert sorted(str(x)) == sorted(str(z))
    for k in (1, 2, 3):
        def histogram(n):
            p = pairs(n)
            return Counter(tuple(p[i:i+k]) for i in range(len(p)-k+1))
        assert histogram(x) == histogram(z)
    assert local_bounds(pairs(x)) == local_bounds(pairs(z)) == (4412, 2392)
    def gaps(n):
        path = []
        for _ in range(6):
            s, q = moments(n)
            path.append(q - 9*s)
            n = step(n)
        return path
    assert gaps(x) == [1060, 4576, 4220, 3446, 3284, 892]
    assert gaps(z) == [1060, 4576, 4220, 3406, 2916, -28]
    return x, z


def inverse_stops(y):
    """Return the first impossible folded column per possible growth bit, or None on success."""
    if y <= 0:
        raise ValueError("positive target required")
    d = list(map(int, str(y)[::-1]))
    stops = {}
    for growth in (0, 1):
        length = len(d) - growth
        if length < 1 or (growth and d[-1] != 1):
            continue
        states = {(0, growth)}
        for i in range((length+1)//2):
            j = length-1-i
            new = set()
            for low_in, high_out in states:
                for p in range(int(i == 0), 19):
                    low_out, low_digit = divmod(p+low_in, 10)
                    high_in = d[j] + 10*high_out - p
                    if low_digit != d[i] or high_in not in (0, 1):
                        continue
                    if i == j and (p % 2 or low_in != high_in or low_out != high_out):
                        continue
                    if i+1 == j and low_out != high_in:
                        continue
                    new.add((low_out, high_in))
            states = new
            if not states:
                stops[growth] = i
                break
        else:
            stops[growth] = None
    return stops


def check_predecessors():
    for build, expected in [(collision, {0: 14}), (triple_collision, {0: 0, 1: 13}),
                            (lifted_collision, {0: 0, 1: 63})]:
        x, z = build()
        assert None in inverse_stops(x).values()
        assert inverse_stops(z) == expected
        assert None in inverse_stops(step(z)).values()


def replay(through):
    import numpy as np

    # 0..18 encodes a known digit, 19+p the two options from a preceding 9.
    opts = [choices(i, 0) for i in range(19)] + [choices(i, 9) for i in range(19)]
    lut = np.array([[min(cost(a,b) for a,b in product(u,v)) for v in opts]
                    for u in opts], dtype=np.int16)
    index = np.arange(through + 4, dtype=np.int32)
    d = np.array([6, 9, 1], dtype=np.int16)
    small, equal, failures = [], [], [[], []]
    worst = [None, None]
    ratio = None
    x = 196
    for t in range(through + 1):
        p = d + d[::-1]
        s, q = int(p.sum()), int((p*p).sum())
        if q <= 9*s:
            small.append(t)
        if q == 11*s:
            equal.append((t, len(p), s, q))
            assert np.any((p != 0) & (p != 11))
        if t >= 261 and (ratio is None or q*ratio[1] < ratio[2]*s):
            ratio = t, s, q
        # The last non-9 sets the outgoing carry. Index zero means no carry.
        last = np.maximum.accumulate(np.where(p == 9, 0, index[1:len(p)+1]))
        carry = np.zeros(len(p)+1, dtype=np.int16)
        carry[1:] = (p >= 10)
        carry[1:] = carry[last]
        grow = int(carry[-1])
        y = p + carry[:-1] - 10*carry[1:]
        if grow:
            y = np.append(y, np.int16(1))
        assert not np.array_equal(y, y[::-1])
        if t < 600:
            assert str(x) == ''.join(map(str, d[::-1]))
            x = step(x)
        if 260 <= t < through:
            labels = np.empty(len(p)+1, dtype=np.int16)
            labels[0] = p[0] % 10
            labels[1:-1] = np.where(p[:-1] == 9, 19+p[1:], (p[1:]+(p[:-1] >= 10)) % 10)
            labels[-1] = 1
            scores = [int(lut[w, w[::-1]].sum()) for w in (labels[:-1], labels)]
            if t < 600:
                assert tuple(scores) == local_bounds(p.tolist())
            py = y + y[::-1]
            assert scores[grow] <= int((py*(py-9)).sum())
            for b in (0, 1):
                v = scores[grow ^ b]
                if v <= 0:
                    failures[b].append(t)
                if worst[b] is None or v*worst[b][2] < worst[b][1]*len(p):
                    worst[b] = t, v, len(p)
        d = y
    print("Last input width", len(p), "Q <= 9S", small, "Q = 11S (t,L,S,Q)", equal)
    print("Minimum Q/S from 261 (t,S,Q)", ratio)
    print("Local lower bound failures (actual, alternate width)", [(len(a),a[:10]) for a in failures])
    print("Minimum bound per input column (t,bound,L)", worst)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--through", type=int, default=10000)
    args = parser.parse_args()
    if args.through < 261:
        parser.error("through must be at least 261")
    check_predecessors()
    replay(args.through)
