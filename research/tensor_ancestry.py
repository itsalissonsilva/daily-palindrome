"""Contract all seven-return prefix preimages, varying the last target sum.

Run with python -B -m research.tensor_ancestry. Every layer permits an
arbitrary carry from the unobserved interior, so a surviving prefix is
necessary for an actual history. It need not have a physical completion.
"""
from functools import cache
from math import gcd

from .first_depth import edges, row, step


TARGET = (17, 9, 9, 11, 9, 15, 9)
GROW = (0, 1, 1)
STAY = (0, 0, 10)


def binary_coordinates(vectors):
    """Express each bit vector in a common independent basis over F_2."""
    basis, result = {}, {}
    for node, v in vectors.items():
        coord = 0
        while v:
            pivot = v.bit_length() - 1
            if pivot not in basis:
                basis[pivot] = v, 1 << len(basis)
            row, bit = basis[pivot]
            v ^= row
            coord ^= bit
        result[node] = coord
    return result, len(basis)


def rational_rank(rows):
    """Eliminate over the rationals using integer rows throughout."""
    basis = {}
    for row in rows:
        while row:
            j = min(row)
            if j not in basis:
                basis[j] = row
                break
            u = basis[j]
            row = {i: u[j] * row.get(i, 0) - row[j] * u.get(i, 0)
                   for i in row.keys() | u.keys()}
            divisor = gcd(*row.values())
            row = {i: x // divisor for i, x in row.items() if x}
    return len(basis)


def contract():
    # Internal vertices are positive. Each leaf stores minus the mask of
    # attainable last target symbols. Zero means the empty language.
    nodes = [()]
    index = {}

    def intern(children):
        row = tuple(children)
        if not any(row):
            return 0
        if row not in index:
            index[row] = len(nodes)
            nodes.append(row)
        return index[row]

    def join(a, b):
        if not b or a == b:
            return a
        if not a:
            return b
        if a < 0:
            assert b < 0
            return -((-a) | (-b))
        return merge(min(a, b), max(a, b))

    @cache
    def merge(a, b):
        return intern(join(x, y) for x, y in zip(nodes[a], nodes[b]))

    @cache
    def pre(v, state, outer=False):
        if v <= 0:
            return v
        out = [0] * 19
        for q, child in enumerate(nodes[v]):
            if not child:
                continue
            for p, frame in edges(state, q):
                if outer and p == 0:
                    continue
                out[p] = join(out[p], pre(child, frame))
        return intern(out)

    @cache
    def select(v, last):
        if v <= 0:
            return -1 if (-v) & (1 << last) else 0
        return intern(select(child, last) for child in nodes[v])

    @cache
    def count(v):
        if v <= 0:
            return int(v != 0)
        return sum(count(child) for child in nodes[v])

    def profile(root):
        # A suffix indicator at a node concatenates its 19 children's
        # indicators. Replacing the latter by independent coordinates
        # preserves all linear relations at this cut.
        layers = [{root}]
        for _ in TARGET:
            layers.append({w for v in layers[-1] for w in nodes[v] if w})
        assert layers[-1] == {-1}
        # Only the fifth cut needs a separate rational calculation.
        # All other binary ranks saturate a row or column count.
        fifth = rational_rank(
            {(i, j): 1 for i, w in enumerate(nodes[v])
             for j, q in enumerate(nodes[w]) if q}
            for v in sorted(layers[5])
        )
        coords, dim = {-1: 1}, 1
        ranks = [dim]
        for layer in reversed(layers[:-1]):
            vectors = {
                v: sum(coords.get(w, 0) << (dim * i)
                       for i, w in enumerate(nodes[v]))
                for v in layer
            }
            coords, dim = binary_coordinates(vectors)
            ranks.append(dim)
        return tuple(map(len, layers)), tuple(reversed(ranks)), fifth

    root = intern(-(1 << j) for j in range(19))
    for x in reversed(TARGET[:-1]):
        root = intern(root if j == x else 0 for j in range(19))
    counts = []
    for _ in range(7):
        current, root = root, 0
        for s in range(5):
            root = join(root, pre(current, GROW, True))
            if s < 4:
                current = pre(current, STAY, True)
        counts.append(count(select(root, TARGET[-1])))

    chosen = select(root, TARGET[-1])
    labels = {(i, j % 9) for i, v in enumerate(nodes[chosen])
              for j, w in enumerate(nodes[v]) if w}
    restricted = nodes[root][15]
    by_last = tuple(sum(count(select(nodes[restricted][j], last)) for j in (2, 11))
                    for last in range(19))
    thirds = {
        last: sorted({k for j in (2, 11)
                      for k, v in enumerate(nodes[nodes[restricted][j]])
                      if select(v, last)})
        for last, n in enumerate(by_last) if n
    }
    return counts, sorted(labels), profile(chosen), by_last, thirds


def replay():
    """Show why the first two sums alone cannot exclude this six-sum prefix."""
    for seed, second in ((819501052240104817, 2), (869501052240104857, 11)):
        x = seed
        assert row(x)[:3] == (15, second, 17)
        for move in "GSGSSGSGSSSGSGSGS":
            y = step(x)
            assert len(str(y)) - len(str(x)) == int(move == "G")
            assert str(y) != str(y)[::-1]
            x = y
        assert x == 9006470327017107120855998
        assert row(x)[:7] == TARGET[:-1] + (0,)
        y = step(x)
        assert len(str(y)) == len(str(x)) + 1
        assert str(y) != str(y)[::-1] and max(row(y)) == 8
        z = step(y)
        assert z == 88022665885277258856622088 and str(z) == str(z)[::-1]
        print("Seed", seed, "seventh checkpoint", x, "first hit at step 19", z)


def check():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    replay()
    counts, labels, (sizes, ranks, fifth), by_last, thirds = contract()
    assert counts == [178, 872, 348, 3280, 11660, 27479, 67682]
    assert len(labels) == 32
    assert [j for i, j in labels if i == 15] == [3, 4, 8]
    assert sizes == (1, 8, 44, 100, 222, 461, 503, 1)
    assert ranks == (1, 8, 44, 100, 222, 206, 19, 1)
    assert fifth == 206
    assert by_last == (1256, 1256) + (0,) * 16 + (2137,)
    assert thirds[0] == thirds[1] == [2, 8, 11, 17]
    assert thirds[18] == [0, 1, 4, 5, 8, 9, 10, 13, 14, 17]

    from .two_ended import forward_step
    for bit in (0, 1):
        move, q = forward_step(TARGET[:-1] + (18,), bit)
        assert move == 'G' and q[0] == 8 and q[6] == 15
        for b in (0, 1):
            stay, r = forward_step(q, b)
            assert stay == 'S' and r[0] >= 16

    print("Distinct prefixes at each depth", counts)
    print("Possible leading types", labels)
    print("Nonempty residual counts", sizes)
    print("Binary flattening ranks", ranks)
    print("Rational flattening ranks", ranks[:5] + (fifth,) + ranks[6:])
    print("Restricted source counts indexed by final target sum", by_last)
    print("Initial third sums by final target sum", thirds)


if __name__ == "__main__":
    check()
