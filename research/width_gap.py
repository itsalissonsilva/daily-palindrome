"""Sharp bound on successive widths visited by a carry-free row."""
from functools import lru_cache
from itertools import product
from research.first_depth import row, step, realize


def advance(w):
    """Use each possible carry entering the far end of the high prefix."""
    lo = []
    a = 0
    for u in w:
        a, d = divmod(u+a, 10)
        lo.append(d)
    for b in (0, 1):
        high = []
        for u in reversed(w):
            b, d = divmod(u+b, 10)
            high.append(d)
        if b:
            high.append(1)
        yield tuple(i+j for i, j in zip(lo, reversed(high))), b


@lru_cache(maxsize=50000)
def successors(w):
    """After the known doubling, 0..3 stays, one growth and 0..3 stays."""
    same = {tuple(2*u for u in w)}
    grown = set()
    for _ in range(4):
        later = set()
        for u in same:
            for v, g in advance(u):
                (grown if g else later).add(v)
        same = later
    result = set()
    for _ in range(4):
        result.update(v for v in grown if max(v) < 10)
        grown = {v for u in grown for v, g in advance(u) if not g}
    return frozenset(result)


@lru_cache(maxsize=50000)
def survives(w, jumps):
    return jumps == 0 or any(survives(u, jumps-1) for u in successors(w))


def frontier():
    current = {()}
    result = []
    for _ in range(7):
        current = {p+(j,) for p in current for j in range(0 if p else 1, 10)
                   if survives(p+(j,), 6)}
        result.append(sorted(current))
    return result


def visits(n):
    initial = len(str(n))
    times = {}
    for t in range(30):
        w = row(n)
        if len(w) >= initial+7:
            break
        if max(w) < 10:
            times.setdefault(len(w), t)
        n = step(n)
    else:
        raise ArithmeticError("uncovered widths")
    return times


def check_ancestry():
    """Relax the inner carry, covering all sufficiently wide real parents."""
    targets = {(11, 8, 1), (5, 14, 0)}
    edges = {(p, g, v) for p in product(range(19), repeat=3) if p[0]
             for v, g in advance(p) if v in targets}
    if edges != {((5, 14, 0), 0, (11, 8, 1))}:
        raise ArithmeticError(edges)
    a, b, c = (2, 17, 0, 0), (5, 14, 1, 0), (11, 8, 3, 0)
    targets = {a, b, c}
    edges = {(p, g, v) for p in product(range(19), repeat=4) if p[0]
             for v, g in advance(p) if v in targets}
    if edges != {(a, 0, b), (b, 0, c)}:
        raise ArithmeticError(edges)


@lru_cache(None)
def review():
    check_ancestry()
    roots = frontier()
    if roots[-1]:
        raise ArithmeticError(roots[-1])
    checked = 0
    for length in range(1, 7):
        for p in product(range(10), repeat=(length+1)//2):
            if not p[0] or length % 2 and p[-1] % 2:
                continue
            n = realize(p+p[:length//2][::-1])
            if len(visits(n)) == 7:
                raise ArithmeticError(n)
            checked += 1
    times = visits(213231311)
    if times != {9: 0, 10: 4, 11: 7, 12: 10, 13: 12, 14: 14}:
        raise ArithmeticError(times)
    return checked, "short carry-free rows", dict(survivors=list(map(len, roots)), times=list(times.values()))


if __name__ == "__main__":
    print(review())
