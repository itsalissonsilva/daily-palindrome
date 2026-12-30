"""Finite automata for the exact inverse of an odd flat row at any width.

Run with --discover to rebuild the large machines. The default is a short
decimal replay of the certificate, independent of the search.
"""
import argparse
from itertools import product

from research.flat_depth import S, G, edges, flat, realize, row, step
from research.shared_history import first_path, parents


# Each state consists of labeled transitions and a set of accepted centers.
# Center -1 denotes an even-width meeting. State zero is never re-entered.
ODD = ([({(1, 1)}, set()), ({(2, 1)}, {2})], True)
HISTORY = "GSSSGGSSGSGSSS"


def lift(machine, mode):
    """Recognize exactly the input rows mapping to machine in this mode."""
    old, odd = machine
    growth = mode == "G"
    is_odd = odd ^ growth
    start = (0, G if growth else S)
    ids = {start: 0}
    todo = [start]
    raw, rev, live = [], {}, set()
    for index, (i, s) in enumerate(todo):
        a, b, h = s
        adj, accept = old[i]
        center = set()
        if is_odd:
            for p in range(0 if index else 2, 19, 2):
                top, d = divmod(p+a, 10)
                if top != b:
                    continue
                if growth:
                    ok = any(q == d+h and -1 in old[j][1] for q, j in adj)
                else:
                    ok = 2*d in accept
                if ok:
                    center.add(p)
        elif index and a == b and (2*h if growth else -1) in accept:
            center.add(-1)
        if center:
            live.add(index)
        choices = set()
        for q, j in adj:
            for u, f in edges(s, q):
                if not index and not u:
                    continue
                v = (j, f)
                if v not in ids:
                    ids[v] = len(todo)
                    todo.append(v)
                t = ids[v]
                choices.add((u, t))
                rev.setdefault(t, set()).add(index)
        raw.append((choices, frozenset(center)))
    stack = list(live)
    while stack:
        for i in rev.get(stack.pop(), ()):
            if i not in live:
                live.add(i)
                stack.append(i)
    if not live:
        return None
    # Merge only states agreeing on centers and every labeled successor class.
    live = sorted(live)
    block = {i: int(i != 0) for i in live}
    while True:
        ids, out, reduced = {}, {}, []
        for i in live:
            adj, fin = raw[i]
            c = frozenset((q, block[t]) for q, t in adj if t in block)
            key = (block[i], c, fin)
            if key not in ids:
                ids[key] = len(ids)
                reduced.append((c, fin))
            out[i] = ids[key]
        if block == out:
            return reduced, is_odd
        block = out


def accepts(machine, p):
    if not machine or len(p) % 2 != machine[1]:
        return False
    graph, odd = machine
    states = {0}
    for q in p[:len(p)//2]:
        states = {j for i in states for u, j in graph[i][0] if q == u}
    center = p[len(p)//2] if odd else -1
    return any(center in graph[i][1] for i in states)


def shortest(machine):
    graph, odd = machine
    prev = {0: ()}
    todo = [0]
    for i in todo:
        x = prev[i]
        adj, fin = graph[i]
        if fin:
            return x, ((min(fin),) if odd else ())
        for q, j in sorted(adj):
            if j not in prev:
                prev[j] = x+(q,)
                todo.append(j)
    raise ArithmeticError("empty machine")


def outer_pairs(machine):
    graph, _ = machine
    result = set()
    for u, j in graph[0][0]:
        for q, _ in graph[j][0]:
            result.add((u, q))
        for q in graph[j][1]:
            result.add((u, u if q == -1 else q))
    for q in graph[0][1]:
        result.add((q,))
    return result


def compact():
    """Rebuild only eleven layers, then discard the center and test six columns."""
    machine = ODD
    for mode in HISTORY[:11]:
        machine = lift(machine, mode)
    graph = machine[0]
    paths = {(0, ())}
    for _ in range(6):
        if any(graph[j][1] for j, _ in paths):
            raise ArithmeticError("early center")
        paths = {(t, w+(q,)) for j, w in paths for q, t in graph[j][0]}
    words = {w for _, w in paths}
    expected = set(product((14,), (8, 17), (1, 10), (2, 11), (7, 16), (7, 16)))
    if words != expected:
        raise ArithmeticError("prefix mismatch", words ^ expected)
    sizes = [len(words)]
    for _ in range(4):
        words = {p for w in words for mode in "GS" for p in parents(w, mode, True)}
        sizes.append(len(words))
    if words:
        raise ArithmeticError("older prefix", words)
    return len(graph), sizes


def discover():
    machine = ODD
    for i, mode in enumerate(HISTORY):
        if i >= 11:
            if lift(machine, "G") is not None:
                raise ArithmeticError("surviving growth", i)
        machine = lift(machine, mode)
        print(HISTORY[:i+1], len(machine[0]), flush=True)
    x, center = shortest(machine)
    if realize(x+center+x[::-1]) != BASE:
        raise ArithmeticError("unexpected shortest seed")
    if not accepts(machine, row(seed(1))):
        raise ArithmeticError("missing repetition")
    pairs = outer_pairs(machine)
    if pairs != {(1, 16), (1, 17)}:
        raise ArithmeticError(pairs)
    for p in pairs:
        if any(parents(p, mode, True) for mode in "GS"):
            raise ArithmeticError("predecessor", p)
    return pairs


BASE = 180534183886456406722122817198795980714656262530658667218330925543098272284637736472162790234429022801765855035251556417079496881707221216604543588271425080
TAIL = row(BASE)[1:78]
BLOCK = TAIL[:58] + (4, 11, 12, 9, 5, 0, 0, 0, 0, 1)


def seed(r):
    x = (1,) + BLOCK*r + TAIL
    return realize(x+x[::-1])


def replay(r):
    """Compare both boundaries of the repeated segment in every actual addition."""
    n = seed(r)
    q, modes = first_path(n, 14)
    if not flat(q) or modes != HISTORY or len(q) != 161+136*r:
        raise ArithmeticError("terminal", r)
    if n % 99 != (94+16*r) % 99:
        raise ArithmeticError("split", r)
    j = 3*len(str(n))
    trace = []
    for i in range(15):
        p = row(n)
        w = len(p)
        if r % 99 == 12:
            if not 2*w+348 <= j+i <= 4*w-1412 or n%11 or n%9 != 196*pow(2, j+i, 9)%9:
                raise ArithmeticError("phase", r, i)
        if i == 14:
            break
        if max(p[:1]+p[1+68*r:(w+1)//2]) < 10:
            raise ArithmeticError("missing fixed witness", i)
        y = step(n)
        c = [0]
        for u in p:
            c.append((c[-1]+u)//10)

        def frame(k):
            return c[k], c[w-k], int(str(y)[k]) if c[-1] else 10

        if any(frame(1+68*h) != frame(1) for h in range(1, r+1)):
            raise ArithmeticError("open cut", r, i)
        trace.append(frame(1))
        n = y
    return trace


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--discover", action="store_true")
    parser.add_argument("--compact", action="store_true")
    args = parser.parse_args()
    if args.compact:
        print(compact())
    if args.discover:
        print(sorted(discover()))
    for r in (0, 1, 2, 12):
        print(r, 161+136*r, seed(r) % 99, replay(r))
