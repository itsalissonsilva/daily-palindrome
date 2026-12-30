"""Arithmetic witnesses for the Ramsey and size-change arguments."""
from collections import Counter
from functools import lru_cache

from .alternating_center import Exterior, column_step
from .ramsey_clique import Comb, cut_control
from .rewrite_pumping import decorate
from .termination import raw


def bound(i):
    """Maximum proved number of constant-bit steps at a cut after i digits."""
    if i < 1:
        raise ValueError("positive cut required")
    quadratic = 5*i*(i+1)//2+40*i
    return min(10**i-1, quadratic) if i <= 3 else quadratic


def audit_cuts(seed, steps, cuts):
    n = seed
    runs = {}
    for t in range(steps):
        s = str(n)
        rev = int(s[::-1])
        nxt = n+rev
        for i in cuts:
            if i > len(s):
                continue
            m = 10**i
            a, b = n % m, rev % m
            bit, low = divmod(a+b, m)
            assert 0 < b < m and low == nxt % m
            assert (a > low) == bool(bit) and a != low
            old, k = runs.get(i, (None, 0))
            k = k+1 if old == bit else 1
            assert k <= bound(i)
            runs[i] = bit, k
        n = nxt
    return runs


def forced_outer(a):
    """Next outer sum conditional on a carry in the first two columns."""
    if a >= 10:
        return a-9
    if a == 9:
        return 10
    return 2*a+1


def outer_certificate():
    # Verify a ranking on the outer sums up to the two impossible continuations.
    distance = {2: 0, 9: 0, 8: 0, 17: 0}
    for a in range(1, 19):
        u = a
        path = []
        while u not in distance:
            assert u not in path
            path.append(u)
            u = forced_outer(u)
        for z in reversed(path):
            distance[z] = distance[forced_outer(z)]+1
    assert forced_outer(8) == 17 and forced_outer(17) == 8
    return distance


def delay_control(copies):
    e = Exterior(0)
    assert e.check()
    p = e.seed_row([], copies)
    for t in range(8*copies):
        a, b = p[:2]
        assert (a, b) == tuple(e.A[t % 8][:2])
        assert a >= 10 or b >= 10
        assert a not in (0, 11)
        p = column_step(p)
    return len(p)


def tags(h):
    # On even folded words the omitted center marker is fixed.
    return tuple(0 if a < 9 else 1 if a > 9 else 2+2*f+r
                 for a, f, r in decorate(h+h[::-1])[:len(h)])


def order(values):
    return tuple((a > b)-(a < b) for i, a in enumerate(values)
                 for b in values[:i])


def pair_color(x, y):
    """A joint observation including positions, counts, and both bits on 9s."""
    assert len(x) < len(y) and x[0] >= 10 and y[0] >= 10
    u, v = tags(x), tags(y)
    positions = tuple(j for word in (u, v) for a in (0, 1)
                      for j in (word.index(a, 1), len(word)-1-word[::-1].index(a)))
    aligned = Counter(zip(u, v))
    tail = Counter(v[len(u):])
    sizes = tuple(t.count(a) for t in (u, v) for a in range(6))
    return (x[0], y[0], sum(x) % 9, sum(y) % 9,
            len(x) % 296, len(y) % 296, min(len(y)-len(x), 296),
            order(positions), frozenset(aligned),
            tuple(min(170, aligned[a, b]) for a in (0, 1) for b in (0, 1)),
            tuple(min(6, tail[a]) for a in range(6)),
            tuple(min(20, count) for count in sizes))


@lru_cache(None)
def segment():
    n = 196
    checkpoints = []
    for t in range(5714):
        s = str(n)
        assert s != s[::-1]
        if t in (4285, 5713):
            assert len(s) % 2 == 0
            checkpoints.append(raw(n)[:len(s)//2])
            assert n % 99 == 77
        n += int(s[::-1])
    return tuple(checkpoints)


def comb_obstruction():
    x, y = segment()
    assert (len(x), len(y)) == (895, 1191)
    assert x[0] == y[0] == 17 and x[-1] == 12 and y[-1] == 14
    # Choose the length and digit sum of V for the modular components.
    filler = (0,)*288+((-sum(y)) % 9,)
    v = y+filler
    assert len(v) == 5*296 and sum(v) % 9 == 0
    family = Comb((), v, x)
    expected = pair_color(x, y)
    a, b = tags(x), tags(y)
    aligned = Counter(zip(a, b))
    assert len(aligned) == 31 and all(aligned[z, z] for z in range(6))
    assert all(a.count(z) <= b.count(z) for z in range(6))
    assert Counter(a) == {0:380, 1:403, 2:21, 3:27, 4:31, 5:33}
    assert Counter(b) == {0:545, 1:518, 2:25, 3:33, 4:37, 5:33}
    assert all(t.index(0, 1) == 1 and t.index(1, 1) == 2 for t in (a,b))
    assert min(Counter(b[len(a):])[z] for z in range(6)) >= 6
    for i, j in ((0,1), (1,2), (2,4), (0,5)):
        assert tags(family.word(i)) == tags(v)*i+a
        assert pair_color(family.word(i), family.word(j)) == expected
    return family


if __name__ == '__main__':
    print("Control comb", cut_control())
    print("Transient distances", outer_certificate())
    print("Width after 32 steps", delay_control(4))
    print("Fixed cuts", audit_cuts(196, 512, range(1, 14)))
    witness = comb_obstruction()
    print("Clique repeat and suffix lengths", len(witness.v), len(witness.w))
