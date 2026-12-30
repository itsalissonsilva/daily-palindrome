"""Exact calibration of linear masks and permutation moments. Python 3.10+."""

import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, permutations
import json
from math import comb, lcm, prod
from pathlib import Path

DURER = (16, 3, 2, 13, 5, 10, 11, 8, 9, 6, 7, 12, 4, 15, 14, 1)
CELLS = range(16)
MASKS = tuple(combinations(CELLS, 4))
OUT = Path(__file__).with_name("results.json")


def reduced(rows):
    """Pivot rows of exact reduced row echelon form, keyed by pivot index."""
    basis = {}
    for row in rows:
        v = list(map(Fraction, row))
        for i, w in basis.items():
            if v[i]:
                v = [x - v[i] * y for x, y in zip(v, w)]
        j = next((i for i, x in enumerate(v) if x), None)
        if j is None:
            continue
        v = [x / v[j] for x in v]
        for i, w in basis.items():
            if w[j]:
                basis[i] = [x - w[j] * y for x, y in zip(w, v)]
        basis[j] = v
    return basis


def nullspace(rows):
    basis = reduced(rows)
    for j in range(len(rows[0])):
        if j not in basis:
            v = [int(i == j) for i in range(len(rows[0]))]
            for i, row in basis.items():
                v[i] = -row[j]
            scale = lcm(*(x.denominator for x in v))
            yield tuple(int(scale * x) for x in v)


def incidence(size, indices):
    pos = set(indices)
    return tuple(int(i in pos) for i in range(size))


def lines(n):
    rows = [range(i * n, i * n + n) for i in range(n)]
    cols = [range(i, n * n, n) for i in range(n)]
    diags = [range(0, n * n, n + 1), range(n - 1, n * n - 1, n - 1)]
    return [incidence(n * n, cells) for cells in rows + cols + diags]


def pair_rows(involution):
    return [incidence(len(involution), (i, j)) for i, j in enumerate(involution)
            if i <= j]


def forced(kernel, masks=MASKS):
    return [m for m in masks if all(sum(v[i] for i in m) == 0 for v in kernel)]


def project_odd(v):
    """Return twice the central odd projection."""
    return tuple(x - y for x, y in zip(v, reversed(v)))


def associated_count(n, weight):
    """Weight coefficient from the potential decomposition in notes.md."""
    m, f = divmod(n, 2)
    pairs = n * n // 2

    def completions(singles):
        remaining = weight - singles
        if remaining < 0 or (not f and remaining % 2):
            return 0
        return comb(pairs - singles, remaining // 2)

    total = completions(0)
    for r in range(1, m + 1):
        total += 2 * comb(m, r) * 2**r * completions(n * r)
    if not f:
        total += 2**n * completions(n * n // 4)
    return total


def verify_counts():
    counts, ordinary = {}, {}
    for n in (3, 4, 5):
        magic = lines(n)
        rows = magic + pair_rows(range(n * n - 1, -1, -1))
        kernel = list(nullspace(rows))
        assert len(reduced(magic)) == 2 * n + 1
        ordinary[n] = len(forced(list(nullspace(magic)), combinations(range(n * n), n)))
        assert ordinary[n] == 2 * n + 2 + 4 * (n == 4)
        assert len(kernel) == (n * n // 2) - 2 * (n // 2)
        weights = range(n * n + 1) if n < 5 else (n,)
        counts[n] = {}
        for w in weights:
            found = len(forced(kernel, combinations(range(n * n), w)))
            assert found == associated_count(n, w)
            counts[n][w] = found
    return dict(associated=counts, ordinary=ordinary)


def sign(p):
    return (-1) ** sum(x > y for x, y in combinations(p, 2))


PATHS = [(sign(p), tuple(i * 4 + x for i, x in enumerate(p)))
         for p in permutations(range(4))]


def det_shift(matrix, t):
    return sum(s * prod(t * (j // 4 == j % 4) - matrix[j] for j in path)
               for s, path in PATHS)


def signed_histogram(square):
    hist = Counter()
    for s, path in PATHS:
        hist[sum(square[i] for i in path)] += s
    return {k: v for k, v in hist.items() if v}


def moment(hist, k):
    return sum(count * value**k for value, count in hist.items())


def appearance(square):
    hist = signed_histogram(square)
    # For row sum 34 and n=4 the third moment equals 4! det(M) / 34.
    assert 34 * moment(hist, 3) == 24 * det_shift(square, 0)
    if not hist:
        return ("infinite", 0)
    for k in range(len(hist)):
        value = moment(hist, k)
        if value:
            return (str(k), abs(value))
    raise ArithmeticError("Nonzero histogram has vanishing Vandermonde moments")


def durer_checks():
    constraints = lines(4)
    opposite = pair_rows(range(15, -1, -1))
    assert sorted(DURER) == list(range(1, 17))
    for line in constraints + opposite:
        assert 2 * sum(x * y for x, y in zip(DURER, line)) == 17 * sum(line)
    residual = tuple(2 * x - 17 for x in DURER)
    assert project_odd(residual) == tuple(2 * x for x in residual)
    assert all(residual[4 * i + j] == -residual[4 * (3 - i) + 3 - j]
               for i in range(4) for j in range(4))
    rank = len(reduced([residual[i:i + 4] for i in range(0, 16, 4)]))
    spectrum = [-8, 0, 8, 34]
    assert rank == 2 and all(det_shift(DURER, t) == 0 for t in spectrum)
    hist = signed_histogram(DURER)
    moments = [moment(hist, k) for k in range(5)]
    assert moments == [0, 0, 0, 0, 55296]
    basic = list(nullspace(constraints))
    joint = list(nullspace(constraints + opposite))
    projected = [project_odd(v) for v in basic]
    assert len(reduced(projected + joint)) == len(reduced(projected)) == len(joint)
    families = {
        "magic": forced(basic),
        "opposite": forced(list(nullspace(opposite))),
        "joint": forced(joint),
        "numerical": [m for m in MASKS if sum(DURER[i] for i in m) == 34],
    }
    counts = {k: len(v) for k, v in families.items()}
    assert len(MASKS) == 1820 and tuple(counts.values()) == (14, 28, 52, 86)
    for masks, rows in zip(families.values(), [constraints, opposite, constraints + opposite]):
        assert len(reduced(incidence(16, m) for m in masks)) == len(reduced(rows))
    return dict(square=DURER, line_sum=34, pair_sum=17, residual_rank=rank,
                spectrum=spectrum, moments=moments, signed_histogram=hist,
                mask_counts=counts,
                masks={name: " ".join("".join(format(i, "x") for i in m)
                                      for m in masks)
                       for name, masks in families.items()})


def normal_squares():
    """One square per D4 orbit. The upper left corner is least and d < m."""
    numbers = set(range(1, 17))
    for a, b, c, d in permutations(range(1, 17), 4):
        if a > d or a + b + c + d != 34:
            continue
        rest = numbers - {a, b, c, d}
        for m in sorted(rest):
            p = b + c - m  # the corners sum to 34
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


def dihedral(square):
    for _ in range(4):
        yield square
        yield tuple(square[4 * (i // 4) + 3 - i % 4] for i in CELLS)
        square = tuple(square[4 * (3 - i % 4) + i // 4] for i in CELLS)


def group32():
    """Dihedral images after simultaneous row and column permutations commuting with J."""
    group = set()
    for p in permutations(range(4)):
        if all(p[3 - i] == 3 - p[i] for i in range(4)):
            group.update(dihedral(tuple(4 * p[i // 4] + p[i % 4] for i in CELLS)))
    assert len(group) == 32
    identity = tuple(CELLS)
    assert identity in group
    assert all(tuple(g[i] for i in h) in group for g in group for h in group)
    return group


def normal_checks():
    lines4 = lines(4)
    groups = defaultdict(list)
    appearances = Counter()
    representatives = set()
    for square in normal_squares():
        assert sorted(square) == list(range(1, 17))
        assert all(sum(x * y for x, y in zip(square, line)) == 34 for line in lines4)
        representatives.add(min(dihedral(square)))
        appearances[appearance(square)] += 1
        for oriented in dihedral(square):
            pairing = tuple(oriented.index(17 - x) for x in oriented)
            groups[pairing].append(oriented)
    by_degree = Counter()
    for (degree, _), count in appearances.items():
        by_degree[degree] += count
    assert len(representatives) == sum(appearances.values()) == 880
    assert len(groups) == 25 and len(appearances) == 51
    assert by_degree == {"3": 240, "4": 624, "infinite": 16}
    symmetries = group32()
    orbit_sizes = {}
    for pairing in groups:
        orbit = {tuple(g.index(pairing[i]) for i in g) for g in symmetries}
        assert orbit <= groups.keys()
        orbit_sizes[min(orbit)] = len(orbit)
    fixed = [sum(all(g[p[i]] == p[g[i]] for i in CELLS) for p in groups)
             for g in sorted(symmetries)]
    assert sum(fixed) == 32 * len(orbit_sizes)
    assert sorted(orbit_sizes.values()) == [1, 2, 2, 4, 8, 8]
    # Distinguish the two generators in the order-four exposition.
    intermediate = {}
    for code in ("1324", "2143", "2413"):
        p = [int(i)-1 for i in code]
        extra = tuple(4*p[i//4] + p[i % 4] for i in CELLS)
        subgroup = set(dihedral(tuple(CELLS))) | set(dihedral(extra))
        assert len(subgroup) == 16 and subgroup < symmetries
        assert all(tuple(g[i] for i in h) in subgroup for g in subgroup for h in subgroup)
        intermediate[code] = len({
            min(tuple(g.index(pairing[i]) for i in g) for g in subgroup)
            for pairing in groups
        })
    assert intermediate == {"1324": 7, "2143": 10, "2413": 7}

    # For each oriented pairing compare the real residual space with the
    # linear span of centered normal squares in that same pairing.
    types = {}
    for pairing, members in sorted(groups.items()):
        orbit = {tuple(s.index(17 - x) for x in s) for s in dihedral(members[0])}
        if pairing != min(orbit):
            continue
        kernel = list(nullspace(lines4 + pair_rows(pairing)))
        span = reduced(tuple(2 * x - 17 for x in m) for m in members)
        rank = len(span)
        normal_masks = forced(list(span.values()))
        assert rank == len(kernel) and normal_masks == forced(kernel)
        degree_counts = Counter(appearance(m)[0] for m in members)
        assert all(v * len(orbit) % 8 == 0 for v in degree_counts.values())
        key = "".join(format(i, "x") for i in pairing)
        types[key] = dict(orientations=len(orbit), oriented_size=len(members),
                          dimension=rank, forced_masks=len(normal_masks),
                          degree_counts_mod_D4={d: v * len(orbit) // 8
                                                for d, v in degree_counts.items()})
    assert len(types) == 12
    assert sum(t["orientations"] * t["oriented_size"] for t in types.values()) == 7040
    return dict(orbit_count=len(representatives), degree_counts=by_degree,
                pairing_count=len(groups), pairing_orbits_group32=len(orbit_sizes),
                pairing_orbit_sizes_group32=sorted(orbit_sizes.values()),
                pairing_orbits_order16=intermediate,
                fixed_pairing_histogram_group32=Counter(fixed),
                degree_and_magnitude_classes=len(appearances), link_patterns=types)


def run():
    if not __debug__:
        raise RuntimeError("Run without Python optimization to enable verification")
    return dict(durer=durer_checks(), weight_checks=verify_counts(),
                normal=normal_checks())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="Regenerate results.json")
    args = parser.parse_args()
    result = run()
    payload = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if args.write:
        OUT.write_text(payload, encoding="utf-8", newline="\n")
    elif payload != OUT.read_text(encoding="utf-8"):
        raise ValueError("Recomputed results differ from results.json")
    print(f"Verified {len(MASKS)} masks and {result['normal']['orbit_count']} orbits")


if __name__ == "__main__":
    main()
