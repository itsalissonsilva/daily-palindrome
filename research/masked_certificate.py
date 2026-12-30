"""Standalone exact dual for the three-step masked additive score.

Run python -B -m research.masked_certificate from the project root.
The certificate uses ordinary decimal addition and no graph or solver.
"""
from collections import Counter

from research.singular_certificate import add, free, labels, row


# Each tuple starts at a legal row. The last entry in a continuing
# chain is the output of the last tested inequality.
CONTINUE = ((196, 887, 1675, 7436, 13783),
            (14940, 19881),
            (16851, 32712, 54435, 107880))
# Here the last entry itself contributes the terminal sign inequality.
STOP = ((4983, 8877, 16665), (28772,))
SEEDS = tuple(n for c in CONTINUE for n in c[:-1]) + tuple(n for c in STOP for n in c)
SCALE = 2


def status(n):
    flags = []
    for _ in range(4):
        flags.append(not free(n))
        n = add(n)
    if not all(flags[:3]):
        raise ValueError("A row lies outside the mask")
    return flags[3]


def count(numbers):
    return Counter(e for n in numbers for e in labels(n))


def verify_swap():
    x = 196
    for _ in range(19):
        assert not free(x)
        x = add(x)
    assert x == 16403234045
    y = 35232223253
    a, b = tuple(labels(x)), tuple(labels(y))
    assert len(a) == 6 and a != b
    assert a[:3] + (a[4], a[3]) + a[5:] == b
    assert a[3][1:5] == a[4][1:5] == a[5][1:5] == (0, 0, 0, 0)
    assert (a[3][5], a[4][5]) == (4, 6)
    for expected in (2, 5, 6, 2, 6, 8, 8, 5, 12, 6, 8, 8):
        assert not free(x) and not free(y)
        count_y = carry = 0
        for s in row(y):
            carry = (s + carry) // 10
            count_y += carry
        assert count_y == expected
        x, y = add(x), add(y)
    assert not free(x) and free(y) and y == 1511312121322124
    print("Same histogram at step 19. The exchanged row first becomes free after 12 additions.")


def verify():
    for chain in CONTINUE + STOP:
        for x, y in zip(chain, chain[1:]):
            assert add(x) == y
    assert len(set(SEEDS)) == len(SEEDS) == 12
    terminal = {n for n in SEEDS if not status(n)}
    assert terminal == {chain[-1] for chain in STOP} == {16665, 28772}
    lhs = count(SEEDS)
    rhs = count(add(n) for n in SEEDS if n not in terminal)
    rhs.update(count([196] * SCALE))
    assert lhs == rhs
    assert (1, 1, 0, 1, 1, 13, 0) in lhs
    assert len(lhs) == 29 and sum(lhs.values()) == 34
    # After canceling the internal members of the five chains.
    assert count([4983, 14940, 16851, 28772]) == count([196, 13783, 19881, 107880])
    # Extra comparisons needed for the conditional extension.
    assert not status(19881)
    assert status(107880) and add(107880) == 196581 and not status(196581)
    print("12 inputs, 10 comparisons, 2 terminal signs, 34 events, 29 labels")
    print("The sum of the 12 constraint vectors equals 2 phi(196).")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for verification")
    verify()
    verify_swap()
