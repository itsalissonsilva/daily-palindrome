"""Exact spatial Hankel ranks of decimal endpoint relations.

Run python -B -m research.temporal_rank from the project root.
The core alphabet is (input mirror sum, final mirror sum). Each terminal
column specifies the input end, surplus final pairs and final end.
"""
from collections import defaultdict
from functools import cache
from heapq import heappop, heappush
from math import gcd

EVEN, FREE, START = -1, 26, 27
ENDS = range(-1, 10)


def states(r):
    """Expand one post-cut basis row into physical (low, high, pending) states."""
    if r < 4:
        return [(r // 2, r % 2, None)]
    if r < 8:
        return [((r - 4) // 2, r % 2, 9 - 9 * (r % 2))]
    if r < 26:
        i, d = divmod(r - 8, 9)
        return [(i, 0, d), (i, 1, d + 1)]
    if r == START:
        return [(0, 0, None), (0, 1, 1)]
    return []


@cache
def pair(r, s, killed):
    """One input pair and all its possible output letters and rows."""
    if r == START and s == 0:
        return ()
    results = []
    if (r == FREE or (r == START and killed)) and s < 10:
        results.append((2 * s, FREE))
    for a, b, h in states(r):
        f, lo = divmod(s + a, 10)
        if h is not None and s != 9:
            # A reset emits the sum of the two formal successors as a single P.
            if b == s // 10:
                results.append((lo + h, 8 + 9 * f + s % 10))
            continue
        for e in range(2):
            out, hi = divmod(s + e, 10)
            if out == b:
                if h is None:
                    results.append((lo + hi, 2 * f + e))
                else:
                    results.append((lo + h, 4 + 2 * f + e))
    return tuple(results)


@cache
def end(r, c, killed):
    """Emit a tail consisting of zero or one extra pair and an end, with sign."""
    if r == START and c <= 0:
        return ()
    results = []
    if (r == FREE or (r == START and killed)) and c <= 4:
        results.append(((EVEN if c == EVEN else 2 * c,), -1))
    for a, b, h in states(r):
        if c == EVEN:
            if a == b:
                results.append(((EVEN if h is None else h,), 1))
        else:
            out, digit = divmod(2 * c + a, 10)
            if out == b:
                tail = (digit,) if h is None else (digit + h, EVEN)
                results.append((tail, 1))
    return tuple(results)


def advance(stack, s, killed):
    paths = [(s, ())]
    for r in stack:
        paths = [(v, new + (nr,)) for x, new in paths
                 for v, nr in pair(r, x, killed)]
    return paths


@cache
def finish(r, tail, killed):
    paths = [((), r)]
    for s in tail[:-1]:
        paths = [(w + (v,), nr) for w, node in paths
                 for v, nr in pair(node, s, killed)]
    return tuple((w + extra, weight) for w, node in paths
                 for extra, weight in end(node, tail[-1], killed))


def terminals(stack, c, killed):
    paths = [((c,), 1)]
    for r in stack:
        paths = [(v, a * b) for tail, a in paths
                 for v, b in finish(r, tail, killed)]
    return paths


def machine(t, killed):
    """Retain only stacks that occur on a path from the joint start."""
    work = [(START,) * t]
    index = {work[0]: 0}
    rows, cols = [], [[]]
    ends = defaultdict(dict)
    for i, stack in enumerate(work):
        row = []
        for s in range(19):
            for q, target in advance(stack, s, killed):
                if target not in index:
                    index[target] = len(work)
                    work.append(target)
                    cols.append([])
                j = index[target]
                label = 19 * s + q
                row.append((label, j))
                cols[j].append((label, i))
        rows.append(row)
        for c in ENDS:
            for tail, weight in terminals(stack, c, killed):
                v = ends[c, tail]
                v[i] = v.get(i, 0) + weight
                if not v[i]:
                    del v[i]
    return rows, cols, ends, work


def reduce_vector(v, basis):
    """Fraction-free row reduction over Q using arbitrary precision integers."""
    while v:
        p = max(v)
        a = v[p]
        u = basis.get(p)
        if u is None:
            d = gcd(*v.values())
            if a < 0:
                d = -d
            if d != 1:
                v = {j: x // d for j, x in v.items()}
            basis[p] = v
            return v
        if len(u) == 1:
            del v[p]
            continue
        b = u[p]
        if b != 1:
            v = {j: x * b for j, x in v.items()}
        for j, x in u.items():
            y = v.get(j, 0) - a * x
            if y:
                v[j] = y
            else:
                v.pop(j, None)
        if b != 1 and v:
            d = gcd(*v.values())
            if d > 1:
                v = {j: x // d for j, x in v.items()}
    return None


def closure(edges, initial):
    """Close the span exactly, expanding short basis vectors first."""
    basis, heap = {}, []

    def offer(v):
        w = reduce_vector(v, basis)
        if w:
            heappush(heap, (len(w), len(basis), w))

    for v in sorted(initial, key=len):
        offer(v.copy())
    while heap and len(basis) < len(edges):
        _, _, v = heappop(heap)
        moves = defaultdict(dict)
        for i, x in v.items():
            for label, j in edges[i]:
                out = moves[label]
                a = out.get(j, 0) + x
                if a:
                    out[j] = a
                else:
                    del out[j]
        for u in moves.values():
            offer(u)
    return basis


def growth(stack):
    return sum(4 <= r < 26 for r in stack)


def solve(t, killed):
    rows, cols, terms, work = machine(t, killed)
    reach = closure(rows, [{0: 1}])
    assert len(reach) == len(rows)
    obs = closure(cols, terms.values())
    assert obs[0] == {0: 1}
    if t == 2:
        check_two(killed, work, obs)

    # Noninitial stacks retain the number of growths. The terminal specifies
    # the input and output widths, separating the corresponding Hankel blocks.
    by_size, by_rank = [0] * (t+1), [0] * (t+1)
    for i, stack in enumerate(work[1:], 1):
        g = growth(stack)
        by_size[g] += 1
        if i in obs:
            assert all(not j or growth(work[j]) == g for j in obs[i])
            by_rank[g] += 1
    return len(rows), len(obs), by_size, by_rank


def folded(n):
    x = list(map(int, str(n)))
    m = len(x) // 2
    return tuple(x[i] + x[-1-i] for i in range(m)) + (x[m] if len(x) % 2 else EVEN,)


def replay(t, killed):
    """Compare all encoded outputs on fixed controls with ordinary integer T."""
    controls = (1, 5, 9, 10, 19, 29, 69, 79, 89, 98, 99, 120, 150, 196, 887,
                999, 6699, 9999, 90000, 123454321, 999999999, 999900000,
                900000009, 1000206827388999999095750)
    for seed in controls:
        seed_word = folded(seed)
        frontier = {((START,) * t, ()): 1}
        for s in seed_word[:-1]:
            new = defaultdict(int)
            for (stack, output), weight in frontier.items():
                for q, following in advance(stack, s, killed):
                    new[following, output + (q,)] += weight
            frontier = new
        out = defaultdict(int)
        for (stack, output), weight in frontier.items():
            for tail, sign in terminals(stack, seed_word[-1], killed):
                out[output + tail] += weight * sign
        value = seed
        safe = True
        for _ in range(t):
            digits = list(map(int, str(value)))
            safe &= any(a + b >= 10 for a, b in zip(digits, reversed(digits)))
            value += int(str(value)[::-1])
        expected = {folded(value): 1} if safe or not killed else {}
        assert {word: value for word, value in out.items() if value} == expected, (seed, t, killed)



def check_two(killed, work, obs):
    """The four dead rows and eight growth differences span the missing directions."""
    ids = {state: i for i, state in enumerate(work)}
    missing = []
    for s in [(5, 3), (6, 0), (5, 7), (6, 4)] + ([(6, FREE)] if killed else []):
        missing.append({ids[s]: 1})
    for a in range(1, 9):
        x, y = 8 + a, 16 + a
        missing.append({ids[x, x]: 1, ids[x, y]: -1, ids[y, x]: -1, ids[y, y]: 1})
    assert len(set().union(*missing)) == sum(map(len, missing))
    assert len(obs) + len(missing) == len(work)
    for v in missing:
        for col in obs.values():
            assert not sum(col.get(i, 0) * x for i, x in v.items())


EXPECTED = {
    (1, False): (27, 27, [4, 22], [4, 22]),
    (1, True): (28, 28, [5, 22], [5, 22]),
    (2, False): (487, 475, [16, 170, 300], [16, 168, 290]),
    (2, True): (527, 514, [25, 201, 300], [25, 198, 290]),
    (3, False): (7799, 6999, [64, 960, 3284, 3490], [64, 882, 2896, 3156]),
    (3, True): (8750, 7844, [125, 1337, 3797, 3490], [125, 1219, 3343, 3156]),
}


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    for (t, killed), expected in EXPECTED.items():
        replay(t, killed)
        result = solve(t, killed)
        assert result == expected, (t, killed, result)
        print(t, 'killed' if killed else 'full', *result, flush=True)
