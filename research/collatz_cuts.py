"""Shared histories for the repeated controls in closure_control_196.

Run python -B -m research.collatz_cuts from the repository root.
"""
from itertools import product

from .closure_control_196 import CONTROL, iterate, make_control, summary, windows
from .first_depth import edges, realize, row, send, step
from .spectral_twins import comparison, matching_prefix


# The stack runs from the newest step back to the oldest. The third entry
# stores a pending high digit for growth, with 10 reserved for a stay.
S, G = (0, 0, 10), (0, 1, 1)
EDGE = (17, 9, 9, 11, 9, 15, 9, 10)
COMMON = (5, 11, 1, 11, 6, 2, 5, 11, 1, 11)
JUNCTION = COMMON + (15, 2, 1, 3, 12, 11, 16, 2, 13, 12)
REPEATED = COMMON + (6, 2, 5, 11, 1)


def scan(states, word):
    for letter in word:
        states = {v for u in states for v in send(u, letter)}
        yield states


def schedule(stack):
    return ''.join('S' if h == 10 else 'G' for a, b, h in reversed(stack))


def outer(stack, letter):
    """Every positive integer in the history has a positive outer sum."""
    if not stack:
        yield ()
        return
    for p, state in edges(stack[0], letter):
        if p > 0:
            for rest in outer(stack[1:], p):
                yield (state,) + rest


def upper_bound():
    first = {u for s in product((S, G), repeat=5) for u in outer(s, EDGE[0])}
    front = [first, *scan(first, EDGE[1:])]
    assert len(front[-1]) == 48 and {schedule(u) for u in front[-1]} == {'SGSSS'}
    # Start at any interior position, dropping all boundary correlations.
    stays = list(product(range(2), range(2), (10,)))
    growths = list(product(range(2), range(2), range(10)))
    interior = list(product(stays, stays, stays, growths))
    counts = [list(map(len, front))]
    for word in (JUNCTION, REPEATED):
        trace = list(scan(interior, word))
        assert len(trace[-2]) == 4 and not trace[-1]
        counts.append([len(interior)] + list(map(len, trace)))
    return counts


def three_stays(source, word, target):
    """Recover one oldest input segment for a prescribed output and two cuts."""
    paths = {source: ()}
    for letter in word:
        new = {}
        for (a, b, c), path in paths.items():
            for x, u in edges(a, letter):
                for y, v in edges(b, x):
                    for z, w in edges(c, y):
                        new[u, v, w] = path + (z,)
        paths = new
    return paths[target]


def four_step_seed(extra):
    """Construct an actual ancestor of the specified integer Y_extra."""
    if extra < 0:
        raise ValueError(extra)
    p = row(iterate(CONTROL, 290))
    assert len(p) == 131 and p[65] == 6
    # State number 2*a+b for the two carry bits of a stay.
    def stack(*ids):
        return tuple((i // 2, i % 2, 10) for i in ids)

    cycle = [stack(1, 0, 0), stack(3, 0, 2), stack(1, 0, 1), stack(3, 0, 3)]
    head = {i: three_stays((S, S, S), p[:41], cycle[i]) for i in (0, 1)}
    loop = [three_stays(cycle[i], p[41:47], cycle[(i+1) % 4]) for i in range(4)]
    end = stack(3, 1, 1)
    tail = {i: three_stays(cycle[i], p[47:65], end) for i in (0, 2)}
    middle = 18
    for a, b, _ in reversed(end):
        carry, digit = divmod(middle + a, 10)
        assert carry == b
        middle = 2 * digit
    assert middle == p[65] and all(w[0] > 0 for w in head.values())
    copies = extra + 1
    i = copies % 2
    half = list(head[i])
    for _ in range(copies):
        half.extend(loop[i])
        i = (i+1) % 4
    half.extend(tail[i])
    return realize(tuple(half) + (18,) + tuple(reversed(half)))


def boundary(n, i):
    """Read the actual two carry bits and pending digit at a cut."""
    p = row(n)
    carries, digits = [0], []
    for x in p:
        c, d = divmod(x + carries[-1], 10)
        carries.append(c)
        digits.append(d)
    j = len(p) - i
    return carries[i], carries[j], digits[j] if carries[-1] else 10


def longer_control():
    """Insert before column 46 at time 279, then take twelve real additions."""
    p = row(iterate(CONTROL, 279))
    band = (12,) * 462
    n = realize(p[:46] + band + p[46:-46] + band + p[-46:])
    history = [n]
    for _ in range(12):
        history.append(step(history[-1]))
    return history


def check_longer_control():
    history = longer_control()
    y = history[-1]
    assert row(y)[:44] == row(make_control(0)[1])[:44]
    assert row(y)[:8] == EDGE
    assert [len(row(n)) for n in history] == [1052]*4 + [1053] + [1054]*4 + [1055]*4
    assert all(max(row(n)) >= 10 for n in history)
    assert all(str(n) != str(n)[::-1] for n in history[1:] + [step(y)])
    assert summary(y) == ((1055, 55, 17, 1), True, 9, True)
    target = windows(row(y))
    missing = set(target)
    x = iterate(196, 2115)
    last = None
    for t in range(2115, 4026):
        if t == 2516:
            assert summary(x) == ((1055, 55, 17, 1), False, 18, False)
        z = step(x)
        if missing and len(str(z)) > len(str(x)):
            missing.difference_update(windows(row(x)))
            if not missing:
                last = t
        x = z
    assert (len(target), len(missing), last) == (74, 0, 3380)
    print('Twelve-step control, windows, missing, covered by', len(target), len(missing), last)


def check():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    counts = upper_bound()
    print('Five steps at the edge, then GSSS at the junction and inside the repeat')
    for trace in counts:
        print(*trace)
    for n, size in ((comparison(), 5), (matching_prefix(), 15)):
        word = row(n)[:size]
        start = {u for s in ((S,), (G,)) for u in outer(s, word[0])}
        trace = [start, *scan(start, word[1:])]
        assert trace[-2] and not trace[-1]
    parent, y = make_control(1)
    assert boundary(parent, 41) == boundary(parent, 47) == (1, 1, 10)
    assert boundary(y, 47) == boundary(y, 53) == (0, 1, 2)
    for extra in (0, 1, 2, 3, 4, 77):
        parent, y = make_control(extra)
        p = row(y)
        assert p[:8] == EDGE
        if extra:
            offset = 44 + 6*(extra-1)
            assert p[offset:offset+len(JUNCTION)] == JUNCTION
        if extra >= 2:
            assert p[44:44+len(REPEATED)] == REPEATED
        x = four_step_seed(extra)
        for _ in range(3):
            assert len(row(x)) == len(p)
            x = step(x)
        assert row(x) == row(parent) and step(x) == y
        z = step(y)
        assert len(row(z)) == len(p)+1 and max(row(z)) == 9
        assert str(step(z)) == str(step(z))[::-1]
        print('Extra copies', extra, 'width', len(p), 'four stays replayed')
    # The unmodified row actually has the indicated five-step history.
    x = iterate(CONTROL, 286)
    orbit = [iterate(x, i) for i in range(6)]
    widths = [len(row(n)) for n in orbit]
    assert ''.join('G' if a < b else 'S' for a, b in zip(widths, widths[1:])) == 'SGSSS'
    assert orbit[-1] == make_control(0)[1]
    check_longer_control()


if __name__ == '__main__':
    check()
