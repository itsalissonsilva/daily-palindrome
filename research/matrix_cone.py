"""Convex obstructions to signed matrix scores at a fixed orbit cut.

All proof checks use Python integers. The optional search imports SciPy and
NumPy only to select columns. The selected basis must pass the same checks.
"""
from functools import cache
from math import comb, gcd
from pathlib import Path

from research.singular_certificate import add, free
from research.survival_minor import folded, realize


@cache
def matrix(d, s):
    # 4^d times multiplication by y=x+(s-6)/4 modulo y^d-y^3.
    a = s - 6
    m = [[0]*d for _ in range(d)]
    for i in range(d):
        m[i][i] = a*4**(d-1)
        if i:
            m[i][i-1] = 4**d
        m[i][-1] -= comb(d, i)*a**(d-i)*4**i
        if i <= 3:
            m[i][-1] += comb(3, i)*a**(3-i)*4**(d-3+i)
    return tuple(map(tuple, m))


def multiply(u, v):
    cols = tuple(zip(*v))
    return tuple(tuple(sum(a*b for a, b in zip(r, c)) for c in cols) for r in u)


def column(dims, w):
    values = []
    for d in dims:
        m = matrix(d, w[0])
        for s in w[1:]:
            m = multiply(m, matrix(d, s))
        values.extend(a for row in m for a in row)
    return values + [1]


def positive_relation(columns, rhs):
    """Solve a square system by fraction-free elimination, then cross-multiply."""
    n = len(rhs)
    assert len(columns) == n and all(len(c) == n for c in columns)
    rows = [list(r) for r in zip(*columns, rhs)]
    for r in rows:
        g = gcd(*r)
        assert g
        r[:] = [v//g for v in r]
    previous = 1
    for k in range(n-1):
        p = next(i for i in range(k, n) if rows[i][k])
        rows[k], rows[p] = rows[p], rows[k]
        a = rows[k]
        for b in rows[k+1:]:
            for j in range(k+1, n+1):
                b[j] = (a[k]*b[j] - b[k]*a[j])//previous
            b[k] = 0
        previous = a[k]
    det = abs(rows[-1][-2])
    assert det > 0
    weights = [0]*n
    for i in reversed(range(n)):
        a = rows[i]
        v = det*a[-1] - sum(a[j]*weights[j] for j in range(i+1, n))
        weights[i], remainder = divmod(v, a[i])
        assert not remainder and weights[i] > 0
    g = gcd(*weights)
    weights = [u//g for u in weights]
    total = sum(weights)
    for r, b in zip(zip(*columns), rhs):
        assert sum(x*y for x, y in zip(r, weights)) == total*b
    return weights


def first_free(w):
    n = realize((4,) + w + (19,))
    for i in range(26):
        if free(n):
            return i
        n = add(n)
    return None


def anchor():
    n = 196
    for _ in range(40):
        assert not free(n)
        n = add(n)
    assert folded(n) == (4, 6, 12, 4, 8, 9, 6, 6, 9, 3, 19)
    return folded(n)[1:-1]


def stored(dims):
    name = "matrix_controls_" + "".join(map(str, dims)) + ".txt"
    lines = Path(__file__).with_name(name).read_text(encoding="ascii").splitlines()
    return [tuple(map(int, line.split())) for line in lines]


def verify(dims, controls=None):
    if controls is None:
        controls = stored(dims)
    w = anchor()
    assert all(len(v) == len(w) and all(0 <= x <= 18 for x in v) for v in controls)
    times = [first_free(v) for v in controls]
    assert all(t is not None and 3 <= t <= 25 for t in times)
    for d in dims:
        a, b = matrix(d, 4), matrix(d, 6)
        assert multiply(a, b) != multiply(b, a)
    cols = [column(dims, v) for v in controls]
    weights = positive_relation(cols, column(dims, w))
    print(dims, len(weights), "positive coefficients, first free times",
          min(times), max(times), "denominator digits", len(str(sum(weights))))
    return weights


def search(dims):
    """Optional discovery step, independent of stored support and proof."""
    import random
    import numpy as np
    from scipy.optimize import linprog

    gen = random.Random(196)
    w = anchor()
    controls = []
    for _ in range(43000):
        v = tuple(gen.choices(range(19), k=len(w)))
        if max(v) < 10:
            continue
        t = first_free(v)
        if t is not None and t >= 3:
            controls.append(v)
        if len(controls) == 1800:
            break

    def numeric(v):
        values = []
        for d in dims:
            p = np.eye(d)
            for s in v:
                p = p @ (np.array(matrix(d, s), dtype=float) / 4**d)
            values.extend(p.flatten())
        return values + [1]

    a = np.array([numeric(v) for v in controls]).T
    scale = np.sqrt(np.mean(a*a, axis=1))
    a /= scale[:, None]
    a /= np.linalg.norm(a, axis=0)
    b = np.array(numeric(w))/scale
    result = linprog(np.zeros(len(controls)), A_eq=a, b_eq=b,
                     bounds=(0, None), method="highs")
    if not result.success:
        raise RuntimeError(result.message)
    support = [v for v, z in zip(controls, result.x) if z > 1e-11]
    verify(dims, support)
    return support


FAMILIES = ((4, 5, 6, 7),)


if __name__ == "__main__":
    import sys
    if not __debug__:
        raise RuntimeError("Enable assertions for verification")
    for dims in FAMILIES:
        if "--search" in sys.argv:
            search(dims)
        else:
            verify(dims)
