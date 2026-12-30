"""Reproduce the affine section, branch and literal program counts."""

from argparse import ArgumentParser
from fractions import Fraction
from itertools import product
from pathlib import Path
import json


OUT = Path(__file__).with_name("results.json")


def sections(a, c):
    todo = [c]
    seen = {c}
    for d in todo:
        for bit in (0, 1):
            e = (a * bit + d) // 2
            if e not in seen:
                todo.append(e)
                seen.add(e)
    assert set(range(a)) <= seen
    return sorted(seen)


def limiting_ratio(a, states, edges):
    # z lies in ker(I-P) with w-z in im(I-P). Solve jointly for z and a preimage.
    n = len(states)
    mat = []
    for i, row in enumerate(edges):
        diff = [Fraction(a * int(i == j) - row.count(j), a) for j in range(n)]
        unit = [Fraction(int(i == j)) for j in range(n)]
        mat.append(diff + [Fraction(0)] * (n + 1))
        mat.append(unit + diff + [Fraction(len(states[i]))])
    rank = 0
    for j in range(2 * n):
        pivot = next((i for i in range(rank, 2*n) if mat[i][j]), None)
        if pivot is None:
            continue
        mat[rank], mat[pivot] = mat[pivot], mat[rank]
        v = mat[rank][j]
        mat[rank] = [x/v for x in mat[rank]]
        for i, row in enumerate(mat):
            if i != rank and row[j]:
                mat[i] = [x - row[j]*y for x, y in zip(row, mat[rank])]
        rank += 1
    assert all(not any(row[:-1]) and not row[-1] for row in mat[rank:])
    assert not any(mat[0][1:-1]) and mat[0][0] == 1
    return str(mat[0][-1])


def level_test(a, b, depth):
    c = (a + b) // 2
    E = sections(a, c)
    actual = {0}
    counts = [1]
    layers = [{0}]
    for k in range(1, depth + 1):
        actual = {a*x+d for x in actual for d in E}
        counts.append(len(actual))
        layers.append(actual)
        if a > 1 and c < a:
            assert actual == set(range(a**k))
            N = 1 << (a**k - 1).bit_length()
            offset = c * (a**k - 1) // (a-1)
            assert {(a**k*u + offset)//N for u in range(N)} == actual
        if a > 1 and E == list(range(c+1)):
            assert actual == set(range(1 + c*(a**k-1)//(a-1)))
    result = {"a": a, "b": b, "sections": E, "counts": counts}
    if a == 1:
        gaps = sorted(set(range(c*depth+1)) - {c*depth-x for x in actual})
        assert depth >= c*(c-1)
        result["missing_deficits"] = gaps
        return result
    for L in range(1, 9):
        mod = 1 << L
        order = next(i for i in range(1, mod+1) if pow(a, i, mod) == 1)
        pairs = {(a**k % mod, x % mod) for k, layer in enumerate(layers) for x in layer}
        expected = sum(len({x % mod for x in layers[depth-j]})
                       for j in range(min(depth+1, order)))
        assert len(pairs) == expected
        if a == 3 and L >= 3:
            assert {pow(3, j, mod) for j in range(order)} == {
                x for x in range(mod) if x % 8 in (1, 3)}
    states = [frozenset({0})]
    index = {states[0]: 0}
    edges = []
    for S in states:
        row = []
        for r in range(a):
            dest = frozenset((x+d)//a for x in S for d in E if (x+d)%a == r)
            assert dest
            if dest not in index:
                index[dest] = len(states)
                states.append(dest)
            row.append(index[dest])
        edges.append(row)
    masses = [1] + [0]*(len(states)-1)
    for expected in counts:
        assert sum(m*len(s) for m, s in zip(masses, states)) == expected
        nxt = [0]*len(states)
        for m, row in zip(masses, edges):
            for j in row:
                nxt[j] += m
        masses = nxt
    result.update(states=[sorted(s) for s in states], edges=edges,
                  limit=limiting_ratio(a, states, edges))
    return result


def branches(a, b, depth):
    table = [{0}]
    totals = [1]
    for k in range(1, depth+1):
        fresh = [set() for _ in range(k+1)]
        for h, offsets in enumerate(table):
            A = a**h
            for d in offsets:
                for e in (0, 1):
                    x = A*e+d
                    odd = x % 2
                    y = (a*x+b)//2 if odd else x//2
                    fresh[h+odd].add(y)
        table = fresh
        if k <= 10:
            direct = [set() for _ in range(k+1)]
            for x in range(1 << k):
                h = 0
                for _ in range(k):
                    h += x % 2
                    x = (a*x+b)//2 if x % 2 else x//2
                direct[h].add(x)
            assert table == direct
        if a == 1:
            count = len(set().union(*table))
            assert count == min(2**k, b+1)
        else:
            count = sum(map(len, table))
            if b < a:
                assert all(all(0 <= d < a**h for d in S) for h, S in enumerate(table))
        assert count <= 2 * totals[-1]
        totals.append(count)
    return {"a": a, "b": b, "totals": totals,
            "last_by_odd_count": list(map(len, table))}


def literal(a, b, depth, tree):
    c = (a + b) // 2
    balls = [[{0}]]
    for n in range(1, depth+1):
        layer = [{0}]
        for m in range(1, n+1):
            S = {a*x+c for x in balls[n-1][m-1]}
            if m < n:
                for x in balls[n-1][m]:
                    S.update((x, x//2, (x+a**m)//2))
            if tree:
                for i in range(1, n):
                    for h in range(max(1, m-(n-i)), min(i, m-1)+1):
                        S.update(x+a**h*y for x, y in product(balls[i][h], balls[n-i][m-h]))
            layer.append(S)
        balls.append(layer)
    return [sum(map(len, layer)) for layer in balls]


def compute():
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    cases = [(1, 1, 5), (1, 9, 22), (3, 1, 8), (3, 3, 8), (3, 9, 8),
             (5, 1, 6), (5, 15, 6), (7, 21, 5), (21, 1, 3)]
    return {"levels": [level_test(*args) for args in cases],
            "tails": [branches(a, b, 15) for a, b, _ in cases],
            "classical": {"literal_left": literal(3, 1, 12, False),
                          "literal_tree": literal(3, 1, 12, True),
                          "section_balls": [(3**(n+1)-1)//2 for n in range(13)]}}


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="Regenerate the stored file.")
    args = parser.parse_args()
    result = compute()
    payload = (json.dumps(result, indent=2, sort_keys=True) + "\n").encode()
    if args.write:
        OUT.write_bytes(payload)
    elif payload != OUT.read_bytes():
        raise SystemExit("The computed counts differ from the stored results.")
    print("Verified", len(result["levels"]), "section systems and two literal models.")
