"""Independent orbit cuts for the signed threshold tests in ORDERED_MATRICES.md."""
from collections import defaultdict
from itertools import combinations

from research.singular_certificate import add, free, labels
from research.survival_minor import folded, realize


def delay(w):
    x = realize(w)
    for i in range(33):
        if free(x):
            return i
        x = add(x)
    return None


def triangles(words, events, length):
    """Find three occurrences joined in pairs by at least one dying crossing."""
    cuts = defaultdict(list)
    for t, w in enumerate(words):
        for i in range(len(w)-length):
            block = events[t][i:i+length]
            cuts[block].append((t, i))

    def cross(a, b):
        t, i = a
        u, j = b
        i += length
        j += length
        w = words[t][:i] + words[u][j:]
        m = delay(w)
        if m is not None and events is not words:
            assert tuple(labels(realize(w))) == events[t][:i]+events[u][j:]
        return m

    result = {}
    for block, sites in cuts.items():
        for triple in combinations(sites, 3):
            if all(cross(a, b) is not None or cross(b, a) is not None
                   for a, b in combinations(triple, 2)):
                result[block] = triple
                break
    return result


def check():
    x = 196
    words, events = [], []
    for _ in range(70):
        assert not free(x)
        words.append(folded(x))
        events.append(tuple(labels(x)))
        x = add(x)
    raw = triangles(words, words, 1)
    pairs = triangles(words, words, 2)
    full = triangles(words, events, 1)
    assert set(raw) == {(s,) for s in range(19)}
    assert set(pairs) == {(10, 6), (6, 14), (4, 4), (13, 9), (4, 7)}
    assert len(full) == 12

    # Each index now gives the length of the prefix, including the cut event.
    cuts = [(21, 5), (21, 6), (28, 5)]
    times = []
    for t, i in cuts:
        assert events[t][i-1] == (0, 0, 1, 1, 0, 11, 1)
        a = []
        for u, j in cuts:
            w = words[t][:i]+words[u][j:]
            assert tuple(labels(realize(w))) == events[t][:i]+events[u][j:]
            a.append(None if (t, i) == (u, j) else delay(w))
        times.append(a)
    assert times == [[None, 3, 3], [9, None, 3], [2, 2, None]]

    cuts = [(3, 1), (2, 1), (4, 2), (1, 1), (9, 2),
            (5, 1), (6, 1), (8, 2), (3, 2), (12, 2)]
    for t, i in cuts:
        for u, j in cuts:
            if (t, i) != (u, j):
                assert delay(words[t][:i]+words[u][j:]) <= 20

    assert [delay((s, 29)) for s in range(1, 19) if s != 7] == [
        6, 3, 3, 7, 2, 3, 6, 4, 2, 2, 2, 2, 3, 3, 5, 16, 15]
    assert tuple(labels(realize((6, 29))))[1:] == events[0][1:]
    assert tuple(labels(realize((8, 29))))[1:] == events[0][1:]
    for name, table in (("sum", raw), ("pair", pairs), ("full", full)):
        print(name, len(table), "rank obstructions")
        for key in sorted(table):
            print(key, table[key])
    print("Verified all six event crossings and all 90 raw crossings.")


if __name__ == "__main__":
    check()
