"""Exact nonzero products in the square of the commutator ideal."""
from itertools import product

from research.singular_certificate import add
from research.survival_minor import folded
from research.singular_flags import delay


# The two alternatives in each column are permutations of one another.
CUTS = [
    (19, ((6, 10, 4), (6, 4, 10)), ((4, 6, 22), (6, 4, 22))),
    (11, ((5, 10), (10, 5)), ((7, 4, 19), (4, 7, 19))),
    (29, ((13, 9, 10, 2), (10, 2, 13, 9)), ((4, 14, 14, 25), (14, 4, 14, 25))),
    (10, ((2, 15), (15, 2)), ((3, 2, 19), (2, 3, 19)))
]


def check():
    if not __debug__:
        raise RuntimeError("Enable assertions for verification")
    x = 196
    words = []
    for _ in range(30):
        words.append(folded(x))
        x = add(x)
    for i, (t, left, right) in enumerate(CUTS):
        assert left[0]+right[0] == words[t]
        assert sorted(left[0]) == sorted(left[1])
        assert sorted(right[0]) == sorted(right[1]) and right[0][-1] == right[1][-1]
        for j in range(i, 3 if i < 3 else 4):
            r = CUTS[j][2]
            controls = list(product(left, r))[int(i == j):]
            times = [delay(a+b, 45) for a, b in controls]
            assert None not in times
            print(t, CUTS[j][0], times)


if __name__ == "__main__":
    check()
