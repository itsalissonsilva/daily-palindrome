"""Replay a contradiction for signed order-two thresholds on the orbit of 196.

Run python -B -m research.order_two_threshold from the repository root.
"""

from collections import Counter
from itertools import combinations

from .singular_certificate import add, free, labels
from .survival_minor import folded, realize


# Folded sums, then the end symbol. All three alternatives preserve both levels.
JUMPS = {
    40: (4, 6, 12, 4, 8, 6, 9, 9, 6, 3, 19),
    83: (4, 3, 18, 8, 1, 4, 8, 4, 4, 8, 6, 5, 11, 10, 11, 3, 8, 7, 10, 10, 19),
    86: (7, 13, 10, 10, 11, 13, 11, 11, 16, 10, 12, 9, 10, 11, 12, 10, 10, 6, 5, 7, 24),
}
X = (0, 0, 0, 0, 0, 1, 0)
Y = (0, 0, 0, 0, 0, 3, 0)


def signature(word):
    return Counter(word), Counter(combinations(word, 2))


def survives(n, h):
    for _ in range(h):
        assert not free(n)
        n = add(n)


def exchange(n, i, a, b, delay):
    before = tuple(labels(n))
    assert before[i:i+2] == (a, b)
    after = before[:i] + (b, a) + before[i+2:]
    control = realize(tuple(e[5] for e in after))
    assert tuple(labels(control)) == after
    survives(control, delay)
    z = control
    for _ in range(delay):
        z = add(z)
    assert free(z)
    left, pairs = signature(before)
    right, extra = signature(after)
    assert left == right
    pairs.subtract(extra)
    delta = {key: value for key, value in pairs.items() if value}
    assert delta == {(a, b): 1, (b, a): -1}
    print("Positive", folded(n), "control", control, "delay", delay)
    return delta


def check():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    n = 196
    for t in range(96):
        assert not free(n)
        if t in JUMPS:
            other = realize(JUMPS[t])
            assert folded(n) != JUMPS[t]
            i, j = {40: (5, 7), 83: (6, 8), 86: (9, 14)}[t]
            word = list(labels(n))
            assert word[i:i+2] == word[j:j+2][::-1]
            for k in (i, j):
                word[k], word[k+1] = word[k+1], word[k]
            assert word == list(labels(other))
            assert signature(tuple(labels(n))) == signature(tuple(labels(other)))
            survives(other, 10)
            print("Equal signatures at time", t, "from", folded(n), "to", JUMPS[t])
            n = other
        if t == 30:
            first = exchange(n, 2, X, Y, 10)
        if t == 95:
            second = exchange(n, 14, Y, X, 18)
        n = add(n)
    assert first == {key: -value for key, value in second.items()}
    print("Opposite ordered-pair differences verified.")


if __name__ == "__main__":
    check()
