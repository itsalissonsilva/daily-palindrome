"""Verify four triangular minors for survival witnesses through 196.

Run python -B -m research.matrix_minor from the repository root.
"""
from collections import Counter
from itertools import combinations

from research.singular_certificate import add, free, labels
from research.survival_minor import folded, realize


# Each pair (t, k) uses a cut after k ordinary symbols of the t-th iterate.
FORWARD = (
    (36, 1), (11, 1), (19, 1), (9, 1), (12, 2), (19, 2),
    (20, 2), (8, 1), (0, 1), (8, 2), (23, 4), (1, 1),
    (4, 1), (14, 2), (9, 2), (9, 3), (10, 2), (6, 1),
    (14, 3), (15, 3), (5, 1), (11, 3), (16, 3), (4, 2),
    (7, 2), (12, 4), (29, 6), (5, 2), (16, 4), (35, 8),
)

# Each (n, t, h, k) certifies a safe path of h steps from the row
# of n to the t-th orbit row. The cut is in the initial row of n.
BACKWARD = (
    (111546634100, 21, 2, 1), (70546464406, 20, 0, 2), (7711177, 11, 1, 1),
    (1791961, 9, 3, 1), (8725654267, 21, 3, 1), (3468632, 9, 2, 1),
    (5837275, 9, 1, 1), (2630251, 11, 3, 1), (26752, 4, 0, 1),
    (227574622, 14, 0, 2), (897505798, 17, 1, 1), (94939, 8, 2, 1),
    (60398305, 13, 1, 2), (3763, 2, 0, 1), (7436, 3, 0, 1),
    (17720302760, 21, 4, 3), (4160513, 11, 2, 1), (5837275, 9, 1, 2),
    (65844745, 13, 1, 3), (52514, 5, 0, 1), (2630251, 11, 3, 2),
    (2572741, 13, 5, 2), (2777671, 13, 5, 2), (227574622, 14, 0, 3),
    (4160513, 11, 2, 2), (3493832, 9, 2, 2), (454050344, 15, 0, 3),
    (14655530, 9, 0, 2), (8202112027, 19, 1, 2), (7711177, 11, 1, 2),
    (17720302760, 21, 4, 5), (5837275, 9, 1, 3), (14655530, 9, 0, 3),
    (2937006391, 17, 1, 4), (893100298, 17, 1, 3), (2572741, 13, 5, 3),
    (4873103783, 17, 0, 4), (897505798, 17, 1, 4), (4545443, 13, 4, 3),
    (292192, 7, 1, 2), (7311127, 11, 1, 3), (19422481, 13, 3, 4),
)

EVENT_FORWARD = (
    (28, 1), (11, 1), (22, 1), (13, 3), (0, 1),
    (14, 2), (15, 4), (9, 2), (24, 5),
)

EVENT_BACKWARD = (
    (17720302760, 21, 4, 1), (17933971, 13, 3, 1), (37993729973, 21, 2, 1),
    (4873103783, 17, 0, 1), (35199152, 13, 2, 1), (2630251, 11, 3, 1),
    (292192, 7, 1, 1), (3468632, 9, 2, 2), (14655530, 9, 0, 2),
    (227574622, 14, 0, 2), (2572741, 13, 5, 2), (4160513, 11, 2, 2),
    (35199152, 13, 2, 3), (35976842, 13, 2, 2), (52514, 5, 0, 2),
    (2954663491, 19, 3, 4), (35473727453, 21, 2, 5),
)

# Branch, forward carry, backward carry, pending digit.
STATE = (0, 0, 1, 0)


def first_free(n, bound=50):
    for t in range(bound + 1):
        if free(n):
            return t
        n = add(n)
    raise AssertionError("Cross did not reach a free row within the bound")


def verify(orbit, entries, event_only):
    cuts = []
    counts = Counter()
    exponent = 0
    for n, t, h, k in entries:
        assert 0 <= h <= t < len(orbit) and n > 0
        m = n
        for _ in range(h):
            assert not free(m)
            m = add(m)
        assert folded(m) == folded(orbit[t])
        exponent += t - h
        w = folded(n)
        e = tuple(labels(n))
        assert 0 < k < len(w) and tuple(symbol[5] for symbol in e) == w
        state = e[k][1:5]
        if event_only:
            assert state == STATE
        counts[state] += 1
        cuts.append((w[:k], w[k:], e[:k], e[k:], state))
    assert len(cuts) == len({c[0] for c in cuts}) == len({c[1] for c in cuts})
    times = []
    for (u, _, a, _, s), (_, v, _, b, r) in combinations(cuts, 2):
        n = realize(u + v)
        if s == r:
            assert tuple(labels(n)) == a + b
        times.append(first_free(n))
    return len(cuts), len(times), max(times), exponent, counts[STATE]


def check():
    orbit = [196]
    for _ in range(36):
        orbit.append(add(orbit[-1]))
    assert not any(free(n) for n in orbit)

    def forward(pairs):
        return tuple((orbit[t], t, 0, k) for t, k in pairs)

    results = [
        verify(orbit, forward(FORWARD), False),
        verify(orbit, BACKWARD, False),
        verify(orbit, forward(EVENT_FORWARD), True),
        verify(orbit, EVENT_BACKWARD, True),
    ]
    print("Size, upper crosses, maximum first free time, exponent, cuts at selected state")
    for summary in results:
        print(summary)
    assert results == [
        (30, 435, 47, 387, 7), (42, 861, 46, 452, 10),
        (9, 36, 28, 136, 9), (17, 136, 38, 197, 17),
    ]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for verification")
    check()
