"""Replay one path in the seven-field order-two quotient by integer addition."""

from collections import Counter
from itertools import combinations

from research.singular_certificate import add, free, labels, row
from research.signature_collisions import alternatives
from research.survival_minor import folded, realize


# Each value gives ordinary pair sums followed by the even or central end token.
SUBSTITUTIONS = {
    40: (4, 6, 12, 4, 8, 6, 9, 9, 6, 3, 19),
    86: (7, 13, 10, 11, 10, 12, 15, 12, 8, 13, 14, 8, 10, 10, 11, 12, 10, 6, 5, 7, 24),
    95: (1, 3, 7, 5, 7, 5, 7, 8, 10, 5, 5, 7, 9, 12, 12, 12, 9, 4, 9, 8, 8, 8, 9, 19),
    98: (9, 6, 9, 0, 6, 6, 1, 11, 5, 6, 5, 3, 4, 6, 0, 0, 4, 0, 16, 10, 10, 10, 18, 19),
    102: (1, 3, 8, 8, 6, 4, 3, 5, 0, 2, 2, 0, 5, 10, 12, 8, 11, 16, 13, 7, 3, 9, 14, 8, 22),
    104: (4, 13, 13, 14, 5, 17, 13, 0, 8, 1, 1, 8, 2, 3, 11, 16, 8, 8, 16, 10, 15, 18, 17, 14, 29),
    138: (8, 9, 3, 8, 6, 1, 10, 12, 4, 5, 4, 7, 9, 12, 6, 8, 9, 8, 7, 14, 14, 11, 10, 14, 16, 16, 10, 11, 14, 11, 9, 19),
    154: (4, 8, 10, 8, 7, 9, 7, 7, 0, 9, 5, 7, 7, 4, 11, 15, 8, 4, 7, 11, 8, 3, 4, 10, 9, 2, 4, 9, 4, 4, 5, 9, 5, 8, 26),
    157: (8, 13, 7, 8, 7, 10, 10, 0, 12, 10, 10, 3, 0, 9, 18, 11, 9, 15, 10, 7, 11, 9, 13, 9, 9, 9, 10, 15, 15, 16, 10, 9, 11, 8, 7, 19),
    159: (8, 14, 12, 13, 13, 7, 7, 2, 3, 3, 7, 8, 8, 11, 7, 12, 4, 3, 4, 8, 10, 3, 8, 8, 0, 0, 2, 5, 6, 8, 2, 7, 3, 11, 13, 25),
    161: (8, 7, 16, 10, 11, 9, 13, 14, 12, 15, 11, 15, 12, 15, 14, 13, 9, 11, 10, 16, 8, 7, 14, 14, 7, 0, 4, 5, 4, 10, 11, 9, 12, 10, 11, 10, 19),
    163: (7, 13, 10, 6, 7, 8, 6, 7, 4, 9, 9, 9, 9, 4, 9, 4, 8, 6, 7, 6, 12, 14, 6, 0, 6, 8, 6, 9, 0, 11, 5, 4, 6, 6, 6, 8, 22),
    165: (6, 13, 8, 5, 9, 12, 10, 8, 13, 18, 17, 18, 17, 18, 17, 17, 15, 10, 8, 9, 9, 15, 3, 4, 3, 10, 10, 12, 10, 3, 4, 10, 11, 6, 6, 10, 15, 19),
    167: (4, 10, 14, 10, 1, 15, 6, 10, 16, 16, 16, 16, 16, 16, 16, 14, 10, 4, 10, 9, 0, 1, 8, 15, 15, 8, 3, 7, 8, 8, 16, 10, 4, 8, 7, 5, 4, 23),
}


def signature(x):
    events = tuple(labels(x))
    return Counter(events), Counter(combinations(events, 2))


def verify():
    x = 196
    used = 0
    for t in range(172):
        assert not free(x)
        if t in SUBSTITUTIONS:
            y = realize(SUBSTITUTIONS[t])
            assert folded(y) != folded(x)
            assert signature(x) == signature(y)
            assert not free(y)
            used += 1
            x = y
        if 168 <= t <= 171:
            assert next(alternatives(tuple(labels(x))), None) is None
        if t != 171:
            x = add(x)
    assert used == len(SUBSTITUTIONS) == 14
    p = row(x)
    assert len(p) == 77
    assert [(i, v) for i, v in enumerate(p[:39]) if v >= 10] == [(0, 10), (28, 10)]
    assert len(str(add(x))) == 78
    assert sum(s >= 10 for s in folded(add(x))[:-1]) == 23
    return folded(x)


if __name__ == "__main__":
    print("Verified 14 substitutions from 196 through time 171", verify())
