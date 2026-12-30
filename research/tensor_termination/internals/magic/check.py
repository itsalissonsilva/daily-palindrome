"""Replay the order-four census with integer arithmetic. No dependencies."""

import argparse
import json
from collections import Counter, defaultdict
from itertools import combinations, permutations
from math import prod
from pathlib import Path

HERE = Path(__file__).resolve().parent
R = range(4)
I = tuple(int(i % 5 == 0) for i in range(16))
Q = tuple(4 * t - 1 for t in I)  # 4 times the projection off the ones vector
PERMS = tuple(permutations(R))
PATHS = [(tuple(4 * i + p[i] for i in R),
          (-1) ** sum(x > y for x, y in combinations(p, 2)),
          sum(i == p[i] for i in R) - 1) for p in PERMS]


def normal_squares():
    """Adapt the corner elimination in ../../magic/main.py."""
    numbers = set(range(1, 17))
    for a, b, c, d in permutations(range(1, 17), 4):
        if a > d or a + b + c + d != 34:
            continue
        rest = numbers - {a, b, c, d}
        for m in sorted(rest):
            p = b + c - m
            if m <= d or p <= a or p == m or p not in rest:
                continue
            inner = rest - {m, p}
            for n in sorted(inner):
                o = a + d - n
                if o == n or o not in inner:
                    continue
                center = inner - {n, o}
                for f in sorted(center):
                    g = a + f + p - c - o
                    j, k = 34 - b - n - f, 34 - c - o - g
                    left = center - {f, g, j, k}
                    if len(left) != 4:
                        continue
                    for e in sorted(left):
                        h, i = 34 - e - f - g, 34 - a - m - e
                        ell = 34 - d - p - h
                        if {e, h, i, ell} == left:
                            yield (a, b, c, d, e, f, g, h, i, j, k, ell, m, n, o, p)


def check_normal(w, n):
    assert sorted(w) == list(range(1, n * n + 1))
    target = n * (n * n + 1) // 2
    for i in range(n):
        assert sum(w[i * n:i * n + n]) == sum(w[i::n]) == target
    assert sum(w[::n + 1]) == sum(w[n - 1:-1:n - 1]) == target


def transpose(w):
    return tuple(w[4 * i + j] for j in R for i in R)


def mirror(w):
    return tuple(w[4 * i + 3 - j] for i in R for j in R)


def four(w):
    t = transpose(w)
    return w, t, w[::-1], t[::-1]


def dihedral(w):
    return four(w) + four(mirror(w))


def mul(v, w):
    return tuple(sum(v[4 * i + k] * w[4 * k + j] for k in R) for i in R for j in R)


def dot(v, w):
    return sum(a * b for a, b in zip(v, w))


def split(w, z):
    return tuple(sum(w[i] for i in path) - z for path, _, _ in PATHS)


def hist(values, parity=False):
    h = Counter()
    for x, (_, sign, _) in zip(values, PATHS):
        if parity:
            h[x, sign] += 1
        else:
            h[x] += sign
    return tuple(sorted((x, v) for x, v in h.items() if v))


def moment(h, k):
    return sum(v * t ** k for t, v in h)


def degree(h):
    if not h:
        return 0  # infinity
    return next(k for k in range(len(h)) if moment(h, k))


def opposite(h):
    return tuple(sorted((-x, v) for x, v in h))


def construction():
    """Build horizontal squares by pairing rows by equal sums and differences."""
    groups = [defaultdict(list), defaultdict(list)]
    for x, y in permutations(range(1, 17), 2):
        if x + y != 17:
            row = (x, y, 17 - y, 17 - x)
            groups[0][x + y].append(row)
            groups[1][x - y].append(row)
    pairs = []
    for group in groups:
        pairs.append([a + b for rows in group.values() for a, b in combinations(rows, 2)
                      if len(set(a + b)) == 8])
    out = set()
    for u in pairs[0]:
        remaining = frozenset(range(1, 17)) - set(u)
        for v in pairs[1]:
            if set(v) != remaining:
                continue
            if sum(u[::4] + v[::4]) != 34 or sum(u[1::4] + v[1::4]) != 34:
                continue
            for rows in permutations((u[:4], u[4:], v[:4], v[4:])):
                w = sum(rows, ())
                if sum(w[::5]) == 34:
                    check_normal(w, 4)
                    out.add(w)
    return out


def compound(w, k):
    size = k * k
    if k % 2:
        offset = [1 + k * ((a + b) % k) + (a + 2 * b) % k
                  for a in range(k) for b in range(k)]
    else:
        offset = [v for j in range(1, size // 2 + 1) for v in (j, size + 1 - j)]
    c = tuple(size * (w[4 * i + j] - 1) + (h if i < 2 else size + 1 - h)
              for i in R for a in range(k) for j in R for h in offset[a * k:(a + 1) * k])
    check_normal(c, 4 * k)
    return c


def eight_check(w):
    c = compound(w, 2)
    h = Counter()
    for p in permutations(range(8)):
        sign = (-1) ** sum(x > y for x, y in combinations(p, 2))
        h[sum(c[8 * i + j] for i, j in enumerate(p))] += sign
    assert not any(h.values())
    for k in range(3, 11):
        compound(w, k)
    return dict(matrix=[c[i:i + 8] for i in range(0, 64, 8)],
                distinct_sums=len(h), nonzero_signed_counts=0)


def profile(w):
    w2 = mul(w, w)
    a, rest = divmod(sum(w2[::5]) - 34 ** 2, 2)
    assert not rest
    determinant = sum(sign * prod(w[i] for i in path) for path, sign, _ in PATHS)
    d, rest = divmod(determinant, 34)
    assert not rest
    b = tuple(2 * v - 17 for v in w)  # 2B
    c = mul(b, b)
    assert c == tuple(4 * v - 34 ** 2 for v in w2)
    assert mul(c, b) == tuple(4 * a * t + 2 * d * q for t, q in zip(b, Q))
    assert any(b[4 * i + j] * b[4 * k + l] != b[4 * k + j] * b[4 * i + l]
               for i, k in combinations(R, 2) for j, l in combinations(R, 2))
    assert (4 * a ** 3 == 27 * d ** 2) == (a == d == 0)
    s, t = split(w, 34), split(w2, 34 ** 2)
    h, g = hist(s), hist(t)
    f = tuple(fixed for _, _, fixed in PATHS)
    m, n = degree(h), degree(g)
    assert moment(h, 3) == 24 * d and moment(g, 3) == 24 * d * d
    assert moment(h, 4) == 3 * dot([u - a * q for u, q in zip(c, Q)],
                                   [v * v for v in transpose(b)])
    assert m in (0, 3, 4) and n == (3 if d else 6 if not a else 4)
    if a == d == 0:
        assert any(c)
        assert all(c[4 * i + j] * c[4 * k + l] == c[4 * i + l] * c[4 * k + j]
                   for i, k in combinations(R, 2) for j, l in combinations(R, 2))
        assert all(len({v[i::4] for i in R}) == 4 for v in (c, transpose(c)))
    joint = hist(zip(s, t, f))
    # Sufficient signatures for all positive powers, including the sign of a.
    proof = ((1, a, d, joint) if d else
             (0, abs(a), h, g, opposite(h) if a < 0 else h, opposite(g) if a < 0 else g))
    orbit = min(tuple(v[4 * i + j] for i in p for j in p)
                for p in PERMS for v in (w, transpose(w)))
    vals = tuple(moment(j, k) for j in (h, g) for k in (3, 4, 5, 6))
    return dict(w=w, sim=(a, d), pair=(m, n), apd=h, parity=hist(s, True),
                lead=(m, abs(moment(h, m))), signed=(m, moment(h, m)),
                stream=(h, g), proof=proof, joint=joint, orbit=orbit, vals=vals,
                marked=hist(zip(s, f)), double=hist(zip(s, t)))


def image_sizes(items, key, target):
    mapping = defaultdict(set)
    for p in items:
        mapping[p[key]].add(p[target])
    return dict(sorted(Counter(map(len, mapping.values())).items()))


def determines(items, key, target):
    return set(image_sizes(items, key, target)) == {1}


def records(items, keys):
    return {key: len({p[key] for p in items}) for key in keys}


def paired(x, y):
    return {k: tuple(sorted((x[k], y[k]))) for k in x}


def collision(items, key, target):
    first = {}
    for i, p in enumerate(items):
        j = first.setdefault(p[key], i)
        if p[target] != items[j][target]:
            return [j, i]
    raise AssertionError((key, target))


def calculate():
    squares = sorted(normal_squares())
    assert len(squares) == 880
    oriented, orbits, seen, complete = [], [], set(), set()
    for w in squares:
        x, y = profile(w), profile(mirror(w))
        oriented.extend((x, y))
        orbits.append(paired(x, y))
        for z in (x, y):
            for v in four(z["w"]):
                check_normal(v, 4)
                assert hist(split(v, 34)) == z["apd"] == x["apd"]
                assert hist(split(v, 34), True) == x["parity"]
                assert v not in seen
                seen.add(v)
                if not z["apd"]:
                    complete.add(v)
    assert len(seen) == 7040
    made = construction()
    assert len(made) == 64 and {v for w in made for v in dihedral(w)} == complete
    shifts = sorted(Counter((p["sim"][0], p["vals"][5]) for p in oriented
                             if not p["apd"]).items())
    assert len(shifts) == 4
    census = {f"{m or 'inf'},{n}": 4 * count for (m, n), count in
              sorted(Counter(p["pair"] for p in oriented).items())}
    assert census == {"3,3": 1920, "4,4": 4800, "4,6": 192, "inf,4": 128}
    keys = ("lead", "signed", "apd", "parity", "sim", "stream", "proof", "joint",
            "orbit", "marked", "double", "vals")
    counts = records(oriented, keys)
    pairs = records(orbits, keys)
    assert [counts[k] for k in keys[:8]] == [51, 71, 99, 100, 140, 206, 206, 296]
    assert [pairs[k] for k in keys[:8]] == [51, 71, 99, 100, 100, 156, 156, 220]
    assert determines(oriented, "stream", "proof")
    assert determines(oriented, "vals", "stream")
    assert determines(oriented, "joint", "sim")
    assert determines(oriented, "stream", "parity")
    assert image_sizes(oriented, "stream", "sim") == {1: 194, 2: 12}
    assert image_sizes(orbits, "stream", "sim") == {1: 144, 3: 12}
    ambiguity = defaultdict(set)
    for p in oriented:
        a, d = p["sim"]
        ambiguity[p["stream"]].add((a, d))
    assert all(len(v) == 1 or (len(v) == 2 and all(d == 0 and (-a, 0) in v
                                                  for a, d in v))
               for v in ambiguity.values())
    # All subsets of the eight stated moments.
    moment_counts = {}
    for n in range(1, 9):
        for ix in combinations(range(8), n):
            moment_counts[ix] = len({tuple(p["vals"][j] for j in ix) for p in oriented})
    shortest = [ix for ix, num in moment_counts.items() if num == counts["stream"]]
    shortest = [t for t in shortest if len(t) == len(shortest[0])]
    limits = {str(k): moment_counts[tuple(j for j in range(8) if j % 4 + 3 <= k)]
              for k in (3, 4, 5, 6)}
    details = {}
    for first, second in (("stream", "sim"), ("parity", "sim"), ("sim", "parity")):
        ix = collision(orbits, first, second)
        details[first + "_vs_" + second] = [
            dict(id=j + 1, square=squares[j], sim=orbits[j]["sim"],
                 coeffs=oriented[2 * j]["vals"]) for j in ix]
    data = dict(orientations=len(seen), dihedral_classes=len(orbits),
                oriented_classes=counts, unordered_classes=pairs,
                classes_by_moment_cutoff=limits, shortest_coordinate_sets=shortest,
                degree_pairs=census, horizontal_complete_count=len(made),
                complete_a_and_APD4_square=[[a, v, k * 4] for (a, v), k in shifts],
                compound_check=eight_check(min(made)), examples=details)
    for key, entries in (("oriented", oriented), ("unordered", orbits)):
        data[key + "_fibres"] = {k + "_to_" + j: image_sizes(entries, k, j)
                                  for k, j in (("stream", "sim"), ("sim", "stream"),
                                               ("sim", "parity"), ("parity", "sim"),
                                               ("apd", "parity"), ("joint", "orbit"),
                                               ("joint", "marked"), ("marked", "joint"),
                                               ("double", "joint"))}
    columns = ("apd", "parity", "sim", "stream", "joint", "orbit")
    lookup = {k: {t: i + 1 for i, t in enumerate(sorted({x[k] for x in oriented}))}
              for k in columns}
    table = [("id", "square", "a", "b", "d", "degree", "square_degree",
              "mirror_square_degree", "APD", "parity", "similarity", "stream",
              "joint", "orbit", "mirror_similarity", "mirror_stream",
              "mirror_joint", "mirror_orbit")]
    for i, (x, y) in enumerate(zip(oriented[::2], oriented[1::2])):
        table.append((i + 1, " ".join(map(str, x["w"])), x["sim"][0], y["sim"][0],
                      x["sim"][1], x["pair"][0] or "inf", x["pair"][1], y["pair"][1],
                      *(lookup[k][x[k]] for k in columns),
                      *(lookup[k][y[k]] for k in columns[2:])))
    return {"results.json": json.dumps(data, indent=2, sort_keys=True) + "\n",
            "census.tsv": "".join("\t".join(map(str, row)) + "\n" for row in table)}


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to keep the mathematical checks enabled.")
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true", help="Regenerate both data files")
    options = parser.parse_args()
    for name, content in calculate().items():
        path = HERE / name
        if options.write:
            path.write_bytes(content.encode("utf-8"))
        elif path.read_text(encoding="utf-8") != content:
            raise SystemExit(f"Replay mismatch in {path}")
    print("Verified 880 dihedral classes and 7040 orientations.")
