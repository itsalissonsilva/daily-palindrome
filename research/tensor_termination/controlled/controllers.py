"""Enumerate optimal complete deterministic parity readers for shortcut descent."""

from fractions import Fraction as F
from itertools import product
from bisect import bisect_left
import argparse
import json

FACTORS = (F(1, 2), F(3, 2))


def rounding(levels):
    def index(value):
        return -1 if value < 1 else bisect_left(levels, value)
    return tuple(tuple(index(x * f) for f in FACTORS) for x in levels)


def density(graph):
    """Solve two times the absorption probabilities by integer elimination."""
    n = len(graph)
    a = [[0] * (n + 1) for _ in range(n)]
    for i, pair in enumerate(graph):
        a[i][i] = 2
        for j in pair:
            if j == -1:
                a[i][-1] += 1
            elif j < n:
                a[i][j] -= 1
    last = 1
    for k in range(n - 1):
        pivot = a[k][k]
        assert pivot
        for i in range(k + 1, n):
            for j in range(k + 1, n + 1):
                v = pivot * a[i][j] - a[k][j] * a[i][k]
                assert v % last == 0
                a[i][j] = v // last
        last = pivot
    p = [F(0)] * (n + 1)
    for i in reversed(range(n)):
        p[i] = (F(a[i][-1]) - sum(a[i][j] * p[j] for j in range(i + 1, n))) / a[i][i]
    p.append(F(1))
    assert all(0 <= p[i] <= 1 and 2 * p[i] == p[l] + p[r] for i, (l, r) in enumerate(graph))
    return p[0]


def children(family):
    new = set()
    for levels in family:
        for x, f in product(levels, FACTORS):
            y = x * f
            if y > 1 and y not in levels:
                new.add(tuple(sorted((*levels, y))))
    return new


def optimum(limit):
    family = {(F(1),)}
    best, champion = F(0), ()
    for size in range(1, limit - 1):
        for levels in sorted(family):
            v = density(rounding(levels))
            if v > best:
                best, champion = v, levels
        yield dict(states=size + 2, sets_of_current_size=len(family), density=str(best),
                   levels=list(map(str, champion)), moves=rounding(champion))
        if size < limit - 2:
            family = children(family)


def majority(bound):
    assert bound >= 1
    graph = [(max(-1, i - 3), min(bound, i + 2)) for i in range(bound)]
    prob = density(graph)
    assert 1 - prob <= F(6, 7)**bound
    return str(prob)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("size", type=int, nargs="?", default=12)
    args = parser.parse_args()
    for row in optimum(args.size):
        print(json.dumps(row), flush=True)
