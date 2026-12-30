"""Exact checks of the finite carry calculations in MONOID_INSERTIONS.md.

Run python -B -m research.monoid_insertions from the project root.
"""

from collections import deque
from itertools import product

from .signature_algebra import first_free, path
from .singular_certificate import add, row


def return_word(q, a, b):
    """Find a shortest return in blocks 2, 12, 112 for a finite reader.

    The tables a and b are indexed by state. The state q is reached just
    after the initial event of sum 2. None means this test finds no return.
    """
    previous = {q: None}
    queue = deque([q])
    while queue:
        state = queue.popleft()
        for word, target in [("2", a[state]), ("12", a[b[state]]),
                             ("112", a[b[b[state]]])]:
            if target == q:
                parts = [word]
                while state != q:
                    state, part = previous[state]
                    parts.append(part)
                return "".join(reversed(parts))
            if target not in previous:
                previous[target] = state, word
                queue.append(target)
    return None


def realize(half, center=()):
    """Use the larger half of an odd pair sum at the leading end."""
    p = half + center + half[::-1]
    n = int("".join(str((s + (i < len(half))) // 2) for i, s in enumerate(p)))
    assert row(n) == p
    return n


def loop(s):
    return (0, 0, 0, 0, 0, s, 0)


def compare(orbit, time, replacement):
    prefix, suffix = {13: (1, 2), 17: (4, 5), 19: (3, 5)}[time]
    word = path(orbit[time])
    expected = word[:prefix] + tuple(map(loop, replacement)) + word[suffix:]
    center = {13: (16,), 17: (), 19: (4,)}[time]
    n = realize(tuple(e[5] for e in expected[:-1]), center)
    assert path(n) == expected
    return n


def closed_block(n, cut, block, maxima):
    """Verify a stack of closed paths at a fixed cut, propagating their outputs."""
    trajectory = []
    for t, maximum in enumerate(maxima):
        assert max(row(n)) == maximum
        trajectory.append(block)
        if t + 1 == len(maxima):
            assert max(maximum, *block) < 10
            return trajectory
        assert maximum >= 10 and 0 < cut < len(str(n)) // 2
        _, g, a, b, h, _, _ = path(n)[cut]
        low, high = [], []
        left, right = a, b
        for s in block:
            left, digit = divmod(s + left, 10)
            low.append(digit)
        for s in reversed(block):
            right, digit = divmod(s + right, 10)
            high.append(digit)
        high.reverse()
        assert (left, right) == (a, b)
        if g:
            assert high[-1] == h
            high = [h] + high[:-1]
        block = tuple(x + y for x, y in zip(low, high))
        n = add(n)
    raise AssertionError("An empty stack cannot certify a first free time")


def binary_layers(orbit, w):
    """Evaluate the six symbolic additions on an arbitrary binary word."""
    b = (0,) + tuple(int(x == 1) for x in w) + (0,)
    pairs = tuple(x + y for x, y in zip(b, b[1:]))
    e = tuple(10 + 2*s - int(i == 0) for i, s in enumerate(pairs))
    last = (6, e[0] - 3) + tuple(x + y - 18 for x, y in zip(e, e[1:]))
    last += (e[-1] - 4, 5, 4, 6)
    expected = (
        ((2,) + w + (2, 2, 6, 14), (16,)),
        ((4,) + tuple(2*x for x in w) + (4, 4, 13, 9), (14,)),
        ((8,) + tuple(4*x for x in w) + (8, 9, 7, 0), (10,)),
        ((16,) + tuple(8*x for x in w) + (16, 18, 14, 1), (0,)),
        ((7,) + tuple(14 + s for s in pairs) + (16, 14, 6, 1), ()),
        ((15,) + e + (14, 9, 13, 2), ()),
        (last, (4,)),
    )
    n = compare(orbit, 13, w + (2, 2))
    for i, (half, center) in enumerate(expected):
        assert row(n) == half + center + half[::-1]
        if i < 6:
            assert max(row(n)) >= 10
            n = add(n)
    assert (max(row(n)) >= 10) == any(w[i:i+3] == (1, 1, 1) for i in range(len(w)))


def check():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    up, down = (1, 2, 3, 3), (0, 0, 1, 2)
    assert return_word(1, up, down) == "12"
    assert return_word(0, up, down) is None
    assert return_word(0, (1, 0), (0, 1)) == "22"
    orbit = [196]
    for _ in range(19):
        orbit.append(add(orbit[-1]))
    assert (orbit[13], orbit[17], orbit[19]) == (111589511, 1794102596, 16403234045)
    for time, word in [(13, (2,)), (17, (1,)), (19, (4, 6))]:
        assert row(compare(orbit, time, word)) == row(orbit[time])

    # Local cases include the boundary correction and every interior triple.
    for length in range(5):
        for word in product((1, 2), repeat=length):
            binary_layers(orbit, word)
    assert first_free(realize((6, 14), (16,)), 2) == 2
    for time, replacement, delay in [
        (13, (), 6), (13, (1, 2), 6), (17, (), 20),
        (19, (), 5), (19, (4,), 5), (19, (6,), 3),
        (19, (6, 4), 12), (19, (6, 4, 6), 3),
    ]:
        assert first_free(compare(orbit, time, replacement), delay) == delay

    for symbol, start, base, maxima in [
        (1, 2, 6, (16, 15, 10, 13, 17, 15, 17, 8)),
        (2, 1, 8, (16, 15, 10, 16, 17, 15, 17, 8)),
        (3, 1, 8, (16, 15, 12, 13, 18, 17, 17, 9)),
    ]:
        for k in range(start, base + 1):
            n = compare(orbit, 17, (symbol,) * k)
            assert first_free(n, 7) == 7
        print("Time 17", closed_block(n, 8, (symbol,), maxima))

    for k in range(1, 5):
        n = compare(orbit, 19, (4, 6) + (4,) * k)
        assert first_free(n, 5) == 5
    print("Time 19", closed_block(n, 8, (4,), (10, 13, 17, 15, 17, 8)))

    for before, base, cut, maxima in [
        (True, 5, 8, (16, 14, 10, 18, 17, 17, 15, 13, 12, 14, 18, 18, 16, 17, 9)),
        (False, 3, 5, (16, 14, 10, 16, 14, 16, 14, 13, 9)),
    ]:
        for k in range(base - int(before), base + 1):
            block = (0, 1) * k
            word = block + (2,) if before else (2,) + block
            n = compare(orbit, 13, word)
            assert first_free(n, len(maxima) - 1) == len(maxima) - 1
        start = 1 if before else 2
        assert (cut - start) % 2 == 1 and start < cut < start + 2*base
        print("Time 13", closed_block(n, cut, (1, 0), maxima))
    print("All finite carry identities verified.")


if __name__ == "__main__":
    check()
