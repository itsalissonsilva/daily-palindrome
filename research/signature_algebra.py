"""Small exact witnesses for SIGNATURE_ALGEBRA.md.

Run python -B -m research.signature_algebra from the project root.
Only the explicitly stated controls and the first twenty orbit inputs are used.
"""
from itertools import product

from .singular_certificate import add, labels, row


def path(n):
    return tuple(labels(n))


def count(word, pattern):
    """Coefficient of a monomial in the truncated noncommutative product."""
    v = [1] + [0] * len(pattern)
    for symbol in word:
        for i in reversed(range(len(pattern))):
            if pattern[i] == symbol:
                v[i + 1] += v[i]
    return v[-1]


def first_free(n, bound):
    for t in range(bound + 1):
        if max(row(n)) < 10:
            return t
        n = add(n)
    raise AssertionError("Expected a free row")


def cube():
    times = {(4, 12, 14): 5, (1, 12, 14): 4, (1, 11, 14): 2}
    words = []
    for a, b, c in product((1, 4), (11, 12), (10, 14)):
        if (a, b, c) == (4, 11, 14):
            continue
        number = int(f"{a}{b // 2}{c // 2}{(b+1) // 2}0")
        assert row(number) == (a, b, c, b, a)
        assert first_free(number, 5) == times.get((a, b, c), 1)
        words.append(path(number))
    return words


def scores(orbit):
    controls = cube()
    a, b, c = path(orbit[4])
    left, right = path(orbit[19])[3:5]
    swap = 35232223253
    assert first_free(swap, 12) == 12
    w = path(orbit[19])
    assert path(swap) == w[:3] + (right, left) + w[5:]
    controls.append(path(swap))
    excluded = set().union(*controls)
    assert len(excluded) == 12

    def read(word):
        triple = (count(word, (a, b, c)) - count(word, (b, a, c))
                  - count(word, (c, a, b)) + count(word, (c, b, a)))
        direct = sum(x not in excluded for x in word) + triple + count(word, (left, right))
        signed = (direct - 3 * word.count((0, 0, 0, 1, 0, 9, 1))
                  - 2 * word.count((0, 0, 1, 1, 0, 9, 1))
                  - 2 * word.count((0, 0, 0, 0, 0, 5, 0)))
        return direct, signed

    assert all(read(u) == (0, 0) for u in controls)
    assert all(min(read(path(n))) > 0 for n in orbit)
    assert read(path(orbit[4])) == (1, 1) and read(w) == (1, 1)
    assert read(path(orbit[0])) == (2, 2)
    assert read(path(89)) == (2, 2) and first_free(89, 23) == 23
    return read


def insert(n, cut, high, low, copies):
    """Insert a pair of digit runs into the actual decimal expansion."""
    s = str(n)
    return int(s[:cut] + str(high) * copies + s[cut:-cut] + str(low) * copies + s[-cut:])


def verify_repetition(base, cut, inserted, expected_max):
    """Check a closed local path through an entire stack of additions."""
    assert len(inserted) == len(expected_max)
    result = []
    for t, (x, m) in enumerate(zip(inserted, expected_max)):
        assert max(row(base)) == m
        event = path(base)[cut]
        _, g, a, b, h, _, _ = event
        if t == len(inserted) - 1:
            assert max(m, x) < 10
            break
        assert m >= 10 and 0 < cut < len(str(base)) // 2
        # Test the inserted pair at this cut. Use b on its interior high side,
        # so the high requirement returns to b. Low and pending must also close.
        f, low = divmod(x + a, 10)
        reverse, high = divmod(x + b, 10)
        assert f == a and reverse == b and (not g or h == high)
        assert low + (h if g else high) == inserted[t+1]
        result.append((x, g, a, b, h))
        base = add(base)
    return result


def check():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    orbit = [196]
    for _ in range(19):
        orbit.append(add(orbit[-1]))
    assert (orbit[4], orbit[14], orbit[19]) == (13783, 227574622, 16403234045)
    read = scores(orbit)

    # The first obstruction has a closed formula in n.
    q = insert(196, 1, 5, 4, 1)
    assert path(q) == path(196)[:1] + ((0, 0, 0, 1, 0, 9, 1),) + path(196)[1:]
    assert first_free(q, 2) == 2
    assert read(path(q)) == (3, 0)

    # The second one has its first free input at time five.
    for k in (3, 4):
        q = insert(orbit[4], 2, 5, 4, k)
        assert path(q) == path(orbit[4])[:2] + ((0, 0, 1, 1, 0, 9, 1),)*k + path(orbit[4])[2:]
        assert first_free(q, 5) == 5
        assert read(path(q)) == (k+1, 1-k)
    print("Cut at time four", verify_repetition(q, 5, (9, 0, 0, 0, 0, 0),
                                                  (14, 10, 18, 15, 12, 9)))

    # Insert fives at the fourteenth iterate, preserving every other label.
    w = path(orbit[14])
    for k in (0, 9, 10, 11):
        q = insert(orbit[14], 1, 3, 2, k)
        assert path(q) == w[:1] + ((0, 0, 0, 0, 0, 5, 0),)*k + w[1:]
        assert read(path(q)) == (4+k, 2-k)
        if k:
            assert first_free(q, 14) == 14
    print("Cut at time fourteen", verify_repetition(
        q, 9, (5, 10, 2, 4, 8, 16, 14, 10, 2, 4, 8, 16, 14, 10, 2),
        (14, 10, 17, 11, 18, 16, 15, 13, 15, 16, 15, 18, 17, 16, 9)))
    print("Both cubic scores pass the local constraints and fail propagation.")


if __name__ == "__main__":
    check()
