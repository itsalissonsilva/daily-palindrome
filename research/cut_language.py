"""Determinize all carries behind a specified history of mirror sums."""
from functools import cache
from collections import Counter
from math import gcd
from itertools import product
from .global_cut import WAVE

# A letter is a set of boundary tuples (d_hi, f, b_next, F, H_next).
# The physical first column is 17 and its stay join is 8.
START = ((7, 1, 0, 0, 1), (8, 1, 1, 0, 1))


@cache
def table(letter):
    pairs = {}
    for d, f, b, F, H in letter:
        for p in range(19):
            for r in (0, 1):
                if (p+r)//10 != b:
                    continue
                q = d + (p+f) % 10
                for R in (0, 1):
                    if (q+R)//10 != H:
                        continue
                    y = (q+F) % 10 + (q+R) % 10
                    state = ((p+r) % 10, (p+f)//10, r, (q+F)//10, R)
                    pairs.setdefault((p, y), set()).add(state)
    return {k: tuple(sorted(v)) for k, v in pairs.items()}


def alphabet():
    letters = [START]
    for a in letters:
        for v in table(a).values():
            if v not in letters:
                letters.append(v)
    return letters


@cache
def graph(letter):
    out = [[] for _ in range(19)]
    for (x, y), v in table(letter).items():
        out[x].append((y, v))
    return out


def count(word):
    total = 0
    for i in range(19):
        a = {i: 1}
        for s in word:
            b = {}
            g = graph(s)
            for x, mult in a.items():
                for y, _ in g[x]:
                    b[y] = b.get(y, 0) + mult
            a = b
            if not a:
                break
        total += a.get(i, 0)
    return total


def children(word):
    n = len(word)
    for i in range(19):
        ok = [None]*(n+1)
        ok[n] = {i}
        for t in range(n-1, -1, -1):
            ok[t] = {x for x, y in table(word[t]) if y in ok[t+1]}
            if not ok[t]:
                break
        if not ok[0] or i not in ok[0]:
            continue
        def rec(t, x, path, states):
            if t == n:
                yield path, states
            else:
                for y, s in graph(word[t])[x]:
                    if y in ok[t+1]:
                        yield from rec(t+1, y, path+(x,), states+(s,))
        yield from rec(0, i, (), ())


def letter_data():
    """The raw sum is recoverable even though the right carries were projected."""
    letters = alphabet()
    label = {a: set() for a in letters}
    for a in letters:
        for (x, y), v in table(a).items():
            label[v].add(x)
    assert all(len(s) == 1 for s in label.values())
    raw = {a: next(iter(label[a])) for a in letters}
    for a in letters:
        assert len({(d+f-b, f, F, H) for d, f, b, F, H in a}) == 1
    assert raw[START] == 17
    return raw


def target(j):
    """A cut in the true wave. The letter containing its tuple is unique."""
    letters = alphabet()
    out = []
    for row in WAVE:
        p, _, f, _, F, _ = row[j]
        _, _, _, b, _, H = row[(j+1) % 12]
        state = ((p+b) % 10, f, b, F, H)
        a, = [a for a in letters if state in a]
        out.append(a)
    return tuple(out)


def successor(word, column):
    return tuple(table(a)[x, y] for a, x, y in
                 zip(word, column, column[1:]+column[:1], strict=True))


def projected_pairs():
    """Reach two consecutive times with open ends, then remove dead ends."""
    edges = {}
    queue = [(START, START)]
    seen = set(queue)
    for a, b in queue:
        post = {(u, v) for (_, y), u in table(a).items() for _, v in graph(b)[y]}
        edges[a, b] = post
        for e in post:
            if e not in seen:
                queue.append(e)
                seen.add(e)
    while True:
        left = {a for a, b in seen}
        right = {b for a, b in seen}
        keep = {(a, b) for a, b in seen if a in right and b in left
                and not edges[a, b].isdisjoint(seen)}
        if keep == seen:
            return seen
        seen = keep


def necklace_bound(pairs, n):
    """Burnside count by traces. The inputs are an overapproximation."""
    letters = alphabet()
    index = {s: i for i, s in enumerate(letters)}
    m = len(letters)
    adj = [[index[b] for b in letters if (a, b) in pairs] for a in letters]
    # Keep all arithmetic integral, including the matrix powers.
    import numpy as np
    A = np.zeros((m, m), dtype=object)
    for i, row in enumerate(adj):
        A[i, row] = 1
    ticks = Counter(gcd(k, n) for k in range(n))
    fixed = {k: int(np.trace(np.linalg.matrix_power(A, k))) for k in ticks}
    total = sum(ticks[k]*fixed[k] for k in ticks)
    assert total % n == 0
    return total//n


def physical_four():
    """Exact breadth-first search, without restricting path length or cycles."""
    start = (START,)*4
    dist = {start: 0}
    queue = [start]
    edges = 0
    for word in queue:
        for col, new in children(word):
            assert successor(word, col) == new
            edges += 1
            if new not in dist:
                queue.append(new)
                dist[new] = dist[word]+1
    return dist, edges


def forced_cycle():
    """Allow independent inward carries on every step of a 3-column strip."""
    adj = {(p, q): {(y, z) for y, s in graph(START)[p] for z, _ in graph(s)[q]}
           for p, q in product(range(19), repeat=2)}
    kept = set()
    for start in adj:
        reach = {start}
        for _ in range(48):
            reach = {y for x in reach for y in adj[x]}
        if start in reach:
            kept.add(start)
    return {x: adj[x] & kept for x in kept}


def analyze():
    letters = alphabet()
    print("alphabet", len(letters), Counter(map(len, letters)))
    raw = letter_data()
    pairs = projected_pairs()
    print("viable temporal pairs", len(pairs), "letters", len({a for a, b in pairs}))
    for j in range(12):
        goal = target(j)
        assert all(pair in pairs for pair in zip(goal, goal[1:]+goal[:1]))
        assert tuple(raw[a] for a in goal) == tuple(w[j][0] for w in WAVE)
        assert successor(goal, tuple(w[(j+1) % 12][0] for w in WAVE)) == target((j+1) % 12)
        assert goal[8:]+goal[:8] == target((j+2) % 12)
    print("rotation classes at most", necklace_bound(pairs, 48), flush=True)
    dist, edges = physical_four()
    print("four-pair histories", len(dist), "edges", edges, "max distance", max(dist.values()))
    print("forced cycle", forced_cycle())
    print("one-column continuations at column 1", count((START,)*48))
    s = (START,)*4
    for col in [(13, 5, 6, 8), (14, 0, 11, 17)]:
        s = successor(s, col)
    print("one-column continuations at column 3", count(s*12))


if __name__ == "__main__":
    analyze()
