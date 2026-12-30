"""Check the two carry projections on symmetric digit sums."""
import argparse
import json
from collections import Counter, defaultdict
from itertools import product
from pathlib import Path


def fold(d):
    return tuple(x + y for x, y in zip(d, reversed(d)))


def normalize(p, b):
    c, y = [], []
    bit = 0
    for x in p:
        bit, digit = divmod(x + bit, b)
        y.append(digit)
        c.append(bit)
    return tuple(c), tuple(y + [1] * bit)


def odd(c):
    return tuple(c[i] - c[~i] for i in range(len(c) // 2))


def undo_even(even, n):
    c = [0] * n
    for i, s in enumerate(even[:(n + 1) // 2]):
        c[i] = (c[i - 1] if i else 0) if s == 1 else s // 2
        c[~i] = s - c[i]
    return tuple(c)


def maximum(b, n):
    m, center = divmod(n, 2)
    if m == 0:
        return 1
    if b == 2:
        a, d = 1, 1
        for _ in range(m - 1):
            a, d = d, a + d
        return d
    if not center or b % 2 == 0:
        return 2 ** (m - 1)
    if b == 3 and m > 1:
        return 3 * 2 ** (m - 2)
    return 2 ** m


def choices(c, p, b, i):
    left, right = c[i], c[~i]
    yield left, right, p[i]
    if i and left == right:
        v = p[i] + (1 - 2 * left) * (b - 1)
        if 0 <= v <= 2 * b - 2:
            yield 1 - left, 1 - right, v


def compatible(p, c, b):
    """Count distinct folds sharing the odd projection, overflow and next fold."""
    n = len(p)
    if not c[-1] or n == 1:
        return 1

    def digit_ok(s, u, v):
        return (s + u) // b == v

    counts = {(c[0], c[-1], p[0]): 1}
    for i in range(1, n // 2):
        nxt = Counter()
        for (l, r, s), count in counts.items():
            for a, d, t in choices(c, p, b, i):
                if digit_ok(t, l, a) and digit_ok(s, d, r):
                    nxt[a, d, t] += count
        counts = nxt
    if n % 2 == 0:
        return sum(v for (l, r, s), v in counts.items() if digit_ok(s, l, r))
    return sum(v for (l, r, s), v in counts.items()
               for a, _, t in choices(c, p, b, n // 2)
               if t % 2 == 0 and digit_ok(t, l, a) and digit_ok(s, a, r))


def folds(b, n):
    m = n // 2
    for row in product(range(2 * b - 1), repeat=m):
        if row and not row[0]:
            continue
        for v in (range(0, 2 * b, 2) if n % 2 else [None]):
            if not row and v == 0:
                continue
            yield row + (() if v is None else (v,)) + row[::-1]


def exhaustive(b, n):
    groups = defaultdict(list)
    for p in folds(b, n):
        c, y = normalize(p, b)
        assert undo_even(fold(c), n) == c
        groups[c[-1], odd(c), fold(y)].append((p, c))
    maxima = [0, 0]
    for (g, _, _), rows in groups.items():
        maxima[g] = max(maxima[g], len(rows))
        for p, c in rows:
            assert compatible(p, c, b) == len(rows)
    assert maxima == [int(b > 2 or n > 1), maximum(b, n)], (b, n, maxima)
    return {'base': b, 'width': n, 'folds': sum(map(len, groups.values())),
            'observations': len(groups), 'max_stay': maxima[0], 'max_growth': maxima[1]}


def potential(b, x):
    if x == 1:
        return 0
    if x < b - 1 or x == b:
        return 1
    return 2 if x < 2 * b - 2 else 3


def check_bounds():
    for b in range(2, 129):
        s = (b - 1).bit_length()
        for q in (0, 1):
            p = (1, q, q, 1)
            for _ in range(s):
                c, y = normalize(p, b)
                assert sum(c) == 0
                p = fold(y)
        if b >= 5:
            for x in range(1, 2 * b - 1):
                for a in range(2):
                    g = (x + a) // b
                    z = x % b + (1 if g else x + a)
                    assert potential(b, z) - potential(b, x) <= 1 - 2 * g


def orbit(limit):
    d = (6, 9, 1)
    counts = Counter()
    first = None
    top = None
    for t in range(limit):
        p = fold(d)
        c, y = normalize(p, 10)
        assert d != d[::-1] and y != y[::-1]
        assert undo_even(fold(c), len(c)) == c
        assert str(int(''.join(map(str, d[::-1]))) + int(''.join(map(str, d)))) == ''.join(map(str, y[::-1]))
        v = compatible(p, c, 10)
        counts['growth' if c[-1] else 'stay'] += 1
        if v > 1:
            counts['ambiguous_growth'] += 1
            if first is None:
                first = dict(t=t, x=''.join(map(str, d[::-1])), p=p, c=c, multiplicity=v)
        if top is None or v > top['multiplicity']:
            top = dict(t=t, width=len(d), multiplicity=v)
        d = y
    return dict(rows=limit, counts=counts, first_ambiguity=first, largest=top)


def results():
    check_bounds()
    return dict(sweep=[exhaustive(b, n) for b, stop in
                       [(2, 16), (3, 12), (4, 10), (5, 9), (6, 8), (7, 8), (10, 7)]
                       for n in range(1, stop + 1)],
                orbit_196=orbit(512))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    parser = argparse.ArgumentParser()
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    output = results()
    path = Path(__file__).with_name('results.json')
    serialized = json.dumps(output, indent=2, sort_keys=True) + '\n'
    if args.write:
        path.write_text(serialized, encoding='utf-8')
    else:
        assert path.read_text(encoding='utf-8') == serialized, 'Saved results differ.'
    print(len(output['sweep']), 'width and base cases,',
          sum(r['folds'] for r in output['sweep']), 'folds')
    print(json.dumps(output['orbit_196'], sort_keys=True))
