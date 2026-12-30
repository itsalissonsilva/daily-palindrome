"""Check early degree-two quotient layers by reverse reconstruction.

Run python -B -m research.quotient_crosscheck from the repository root.
"""
import csv
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path

from research.singular_certificate import add, free, labels
from research.survival_minor import folded, realize


TABLE = Path(__file__).with_name("order_two_layers.csv")
FIELDS = ("t", "direct", "signatures", "representatives", "next", "jumps")


def signature(events):
    return (frozenset(Counter(events).items()),
            frozenset(Counter(combinations(events, 2)).items()))


def reverse_fiber(events):
    """Peel off the final interior letter. Check carry legality only at the end."""
    # The initial flag and the end symbol fix the two outside events.
    alphabet = tuple(dict.fromkeys(events[1:-1]))
    index = {e: i for i, e in enumerate(alphabet)}
    sequence = [index[e] for e in events[1:-1]]
    size = range(len(alphabet))
    left = [sequence.count(i) for i in size]
    before = [[0 for _ in size] for _ in size]
    for x, y in combinations(sequence, 2):
        before[y][x] += 1

    def visit(k):
        if k == 0:
            word = (events[0], *(alphabet[i] for i in sequence), events[-1])
            n = realize(tuple(e[5] for e in word))
            if tuple(labels(n)) == word:
                yield tuple(sequence), n
            return
        for y in size:
            if not left[y]:
                continue
            left[y] -= 1
            # Removing a final y deletes one (x, y) for every remaining x.
            row = before[y]
            if all(row[x] >= left[x] for x in size):
                for x in size:
                    row[x] -= left[x]
                sequence[k - 1] = y
                yield from visit(k - 1)
                for x in size:
                    row[x] += left[x]
            left[y] += 1

    # Restore the forward discovery order only to compare the jump count.
    return [n for _, n in sorted(visit(len(sequence)))]


def layers(stop):
    direct = {folded(196)}
    jumps = 0
    for t in range(stop):
        groups = defaultdict(list)
        for w in sorted(direct):
            n = realize(w)
            assert not free(n)
            groups[signature(tuple(labels(n)))].append(n)
        following = set()
        representatives = 0
        for key, members in groups.items():
            root = members[0]
            family = reverse_fiber(tuple(labels(root)))
            assert set(members) <= set(family) and len(family) == len(set(family))
            representatives += len(family)
            expected = Counter(folded(add(root)))
            for n in family:
                assert signature(tuple(labels(n))) == key and not free(n)
                m = add(n)
                v = folded(m)
                assert Counter(v) == expected
                assert not free(m) and not free(add(m))
                if v not in following:
                    following.add(v)
                    jumps += n != root
        yield (t, len(direct), len(groups), representatives, len(following), jumps)
        direct = following


def main(stop=123):
    with TABLE.open(encoding="utf-8-sig", newline="") as handle:
        reader = csv.reader(handle)
        assert tuple(next(reader)) == FIELDS
        expected = [tuple(map(int, line)) for line in reader]
    assert 1 <= stop <= len(expected) == 167
    assert all(t == row[0] for t, row in enumerate(expected))
    assert all(a[4] == b[1] for a, b in zip(expected, expected[1:]))
    for actual in layers(stop):
        assert actual == expected[actual[0]], (actual, expected[actual[0]])
    print("Verified rows 0 through", stop - 1, "with", actual[4], "direct successors")
    # Each event emits a fixed block. Equal event counts at time stop
    # preserve the output histogram, so the last direct test covers stop + 1.
    print("No reachable free input through", stop + 1, "inclusive")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for verification")
    main()
