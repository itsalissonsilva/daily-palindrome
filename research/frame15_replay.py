"""Reproduce the two n=25 GS survivors with ordinary decimal additions.

Run from the repository root with python -B -m research.frame15_replay.
The two rows come from suffix indices 4590 and 4599 in the all-clock sweep.
"""
from .mixed_seam import cap, center, digits, wrap


PREFIXES = (
    [17, 6, 11, 2, 11, 0, 17, 10, 18, 16, 17, 0, 14, 3, 7, 10, 0, 4, 4, 6, 1, 8, 6, 4, 7],
    [17, 6, 11, 2, 11, 0, 17, 10, 18, 16, 17, 0, 14, 3, 7, 10, 0, 13, 13, 15, 10, 8, 6, 4, 7],
)
TRIPLES = ([17, 6, 11], [17, 8, 17], [17, 13, 14], [17, 5, 0])


def mirror(n):
    s = str(n)
    return [int(x) + int(y) for x, y in zip(s, s[::-1])]


def orbit(prefix):
    n = int(digits(wrap(prefix, center(0))))
    assert mirror(n) == wrap(prefix, center(0))
    yield n
    for _ in range(96):
        n += int(str(n)[::-1])
        yield n


def verify():
    a, b = PREFIXES
    assert a[:17] == b[:17] and a[21:] == b[21:]
    assert [y - x for x, y in zip(a[17:21], b[17:21])] == [9] * 4
    x, y = (list(orbit(p)) for p in PREFIXES)
    assert x[1] != y[1] and mirror(x[1]) == mirror(y[1])
    assert x[2:] == y[2:]
    print("Common integer after addition 2", x[2])
    for mask in range(16):
        p = a.copy()
        for i in range(4):
            p[17 + i] += 9 * ((mask >> i) & 1)
        it = orbit(p)
        next(it)
        assert mirror(next(it)) == mirror(x[1])
        assert next(it) == x[2]
    print("All 16 independent lift choices merge by addition 2")
    for p in PREFIXES:
        for t in range(15):
            p = cap(p, t)
            assert wrap(p, center(t + 1)) == mirror(x[4 * (t + 1)])
        try:
            cap(p, 15)
        except ValueError as err:
            assert str(err) == "second growth edge"
        else:
            raise AssertionError("Unexpected success in frame 16")
    first = next(k for k in range(0, 97, 2)
                 if mirror(x[k])[:3] != TRIPLES[(k // 2) % 4])
    assert first == 54 and mirror(x[first])[:3] == [17, 4, 9]
    assert mirror(x[62])[0] == 16
    print("First deviation from the four triples", first)
    print("Outer sum at addition 62", mirror(x[62])[0])
    for k in range(0, 97, 4):
        row = mirror(x[k])
        m = len(row) // 2
        if row[m-3:m+4] != center(k // 4):
            assert k == 72
            print("First center mismatch at a frame boundary", k)
            return
    raise AssertionError("Expected a center mismatch")


if __name__ == "__main__":
    verify()
