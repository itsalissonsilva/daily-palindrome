"""Replay the singular flag construction and its failure using exact arithmetic."""
from collections import Counter, deque
from functools import cache
from itertools import combinations, product
from pathlib import Path

from research.singular_certificate import add, free
from research.survival_minor import folded, realize
from research.order_two_threshold import JUMPS
from research.masked_flow import START, advance, high

CAP = 4
HORIZON = 26
EXCLUDED = JUMPS[40]  # Deliberate choice of branch. No claim about its fate.


def record(word, marks, cap=CAP):
    """Counts in consecutive gaps and the marked sums, terminated by the end."""
    j = 0
    out = []
    for i in tuple(marks) + (len(word)-1,):
        assert j <= i
        c = Counter(word[j:i])
        out.append((tuple(min(c[s], cap) for s in range(19)), word[i]))
        j = i+1
    return tuple(out)


def all_records(w, changes):
    for k in range(min(changes, len(w)-1)+1):
        for marks in combinations(range(len(w)-1), k):
            yield record(w, marks)


EXCLUDED_KEYS = frozenset(all_records(EXCLUDED, 3))


def legal(w):
    return w[0] not in (0, 19, 20)


def delay(w, limit):
    x = realize(w)
    for t in range(limit):
        if free(x):
            return t
        x = add(x)
    return None


def gap_words(counts):
    """Enumerate distinct permutations without expanding repeated symbols."""
    letters = [i for i, n in enumerate(counts) if n]
    left = list(counts)

    def visit(prefix):
        if len(prefix) == sum(counts):
            yield prefix
            return
        for i in letters:
            if left[i]:
                left[i] -= 1
                yield from visit(prefix+(i,))
                left[i] += 1
    yield from visit(())


def representatives(key):
    assert all(CAP not in counts for counts, _ in key)
    blocks = [tuple(v+(s,) for v in gap_words(c)) for c, s in key]
    for p in product(*blocks):
        w = sum(p, ())
        if legal(w):
            yield w


def emits_low(states, symbol):
    """Compose j folded additions and keep branches emitting only low sums."""
    stack = [((), (symbol,))]
    for state in states:
        stack = [(prev+(dst,), emitted) for prev, seq in stack
                 for dst, _, emitted in advance(state, seq)]
    for prev, seq in stack:
        if not high(seq):
            yield prev


def reaches_free(key, j):
    """Exact finite-state fallback for a saturated key, with free input at j.

    States track partially read gap counts still required and j copies of the
    folded addition transducer. It can be expensive at large j.
    """
    start = (0, key[0][0], True, (START,)*j)
    todo = deque([start])
    seen = {start}
    while todo:
        index, need, first, states = todo.popleft()
        counts, mark = key[index]
        choices = [s for s in range(19) if need[s] or counts[s] == CAP]
        arcs = []
        for s in choices:
            new = list(need)
            new[s] = max(0, new[s]-1)
            arcs.append((s, index, tuple(new)))
        if not any(need):
            arcs.append((mark, index+1, () if mark >= 19 else key[index+1][0]))
        for s, k, rest in arcs:
            if first and s in (0, 19, 20):
                continue
            for target in emits_low(states, s):
                if s >= 19:
                    assert all(q is None for q in target)
                    return True
                node = (k, rest, False, target)
                if node not in seen:
                    seen.add(node)
                    todo.append(node)
    return False


@cache
def retained(key):
    if key in EXCLUDED_KEYS:
        return False
    if any(CAP in counts for counts, _ in key):
        return not any(reaches_free(key, j) for j in range(HORIZON))
    return all(delay(w, HORIZON) is None for w in representatives(key))


def positive(w, changes=3):
    assert 0 <= changes <= 3 and legal(w)
    return any(retained(q) for q in all_records(w, changes))


# Two marked positions suffice through time 37. Time 38 requires three.
EARLY = (
    [(0,)]*2 + [(0, 1)]*7 + [(0, 2)]*8 + [(1, 3)]*5
    + [(0, 3), (1, 4), (2, 4), (2, 4), (1, 4), (1, 3), (1, 4), (1, 4)]
    + [(2, 5)]*4 + [(1, 4), (2, 4), (2, 5), (2, 6)]
)
LATE = [
    (2, 4, 6), (1, 3, 6), (2, 5, 8), (2, 5, 8), (2, 5, 8),
    (1, 3, 6), (1, 4, 7), (2, 5, 8), (2, 5, 8), (2, 5, 8), (2, 5, 8),
    (1, 4, 8), (2, 5, 8), (2, 5, 8), (1, 4, 7), (5, 8, 11), (2, 6, 9),
    (2, 5, 10), (2, 6, 10), (3, 7, 11), (2, 6, 10), (3, 8, 10), (3, 7, 10)
]
SMALL = [
    (2, 6, 11, 9, 16, 6, 2, 10, 7, 1, 25),
    (7, 6, 11, 9, 6, 2, 16, 10, 1, 7, 25),
    (9, 9, 6, 11, 6, 16, 2, 10, 7, 1, 25),
    (2, 6, 11, 6, 9, 16, 2, 10, 7, 1, 25),
    (7, 11, 6, 9, 6, 16, 7, 1, 2, 10, 25)
]


def controls(t):
    if t == 38:
        return SMALL
    path = Path(__file__).with_name(f"flag_controls_{t}.txt")
    return [tuple(map(int, line.split())) for line in path.read_text().splitlines()]


def matched_positions(w, v):
    """A mark survives exactly when the letter and its prefix counts match."""
    assert w[-1] == v[-1] and Counter(w) == Counter(v)
    left, right = Counter(), Counter()
    matches = []
    for i, (a, b) in enumerate(zip(w[:-1], v[:-1])):
        if a == b and left == right:
            matches.append(i)
        left[a] += 1
        right[b] += 1
    return matches


def cover(w, t, k, low):
    all_marks = set(combinations(range(len(w)-1), k))
    remaining = all_marks.copy()
    rows = controls(t)
    for expected, *sums in rows:
        v = tuple(sums)
        assert legal(v) and expected == delay(v, HORIZON) and low <= expected
        matches = matched_positions(w, v)
        remaining.difference_update(combinations(matches, k))
    assert not remaining, (t, next(iter(remaining)))
    return len(rows), len(all_marks)


def check():
    if not __debug__:
        raise RuntimeError("Enable assertions for verification")
    x = 196
    assert len(EARLY) == 38 and len(LATE) == 23
    for t in range(80):
        assert not free(x)
        w = folded(x)
        if t <= 60:
            key = record(w, (EARLY+LATE)[t])
            assert all(CAP not in counts for counts, _ in key)
            assert retained(key), (t, w, key)
        if t in (38, 61, 79):
            k, low, expected = {38: (2, 2, (5, 36)), 61: (3, 5, (35, 455)),
                                79: (3, 10, (93, 969))}[t]
            result = cover(w, t, k, low)
            assert result == expected
            print("Time", t, "controls and mark sets", result)
        if t == 40:
            assert not positive(EXCLUDED)
        x = add(x)
    # Check the transducer fallback on examples with known simple answers.
    for w in [(7, 29), (4, 2, 19), (15, 3, 2, 19), (6, 13, 19)]:
        key = record(w, (0,))
        for j in range(3):
            def dies(v):
                n = realize(v)
                for _ in range(j):
                    n = add(n)
                return free(n)
            assert reaches_free(key, j) == any(map(dies, representatives(key)))
    assert reaches_free(record((2, 2, 2, 2, 19), ()), 0)
    assert not reaches_free(record((10, 10, 10, 10, 19), ()), 0)
    print("The four-level candidate first loses positivity at time 61.")


if __name__ == "__main__":
    check()
