"""Exact shortcut graph ranks and binary tail actions."""

from argparse import ArgumentParser
from collections import deque
from fractions import Fraction
from itertools import product
import json
from pathlib import Path


OUT = Path(__file__).with_name("results.json")
PAD = -1


def step(n, a, b):
    return (a * n + b) // 2 if n % 2 else n // 2


def run(n, a, b, t):
    for _ in range(t):
        n = step(n, a, b)
    return n


def forms(a, b, t):
    layer = {(1, 0)}
    for i in range(t):
        layer |= {(a * A, a * B + b * (1 << i)) for A, B in layer}
        assert len(layer) == 1 << (i + 1)
    return frozenset(layer)


def forbidden(a, b, t):
    """Backward layers from 1, paired with their raw endpoints."""
    layer, pairs = {1}, set()
    for i in range(t + 1):
        y = run(1, a, b, t - i)
        pairs.update((n, y) for n in layer)
        prev = {2 * n for n in layer}
        for n in layer:
            x, rem = divmod(2 * n - b, a)
            if not rem and x > 0:
                assert x % 2
                prev.add(x)
        layer = prev
    assert all(run(x, a, b, t) == y for x, y in pairs)
    return frozenset(pairs)


def key(n, q):
    return n % q if n else PAD


def advance(state, u, v, q, D):
    _, _, terms, excluded = state
    x, y = max(0, u), max(0, v)
    nxt = set()
    for A, d in terms:
        e, rem = divmod(A*x + d - D*y, q)
        if not rem:
            nxt.add((A, e))
    if not nxt:
        return None
    dropped = frozenset((n//q, m//q) for n, m in excluded
                        if key(n, q) == u and key(m, q) == v)
    return ((u > 0) if u != PAD else PAD, (v > 0) if v != PAD else PAD,
            frozenset(nxt), dropped)


def coordinates(state, D):
    # Lines on the positive quadrant plus singleton columns for axes and exceptions.
    sx, sy, terms, excluded = state
    row = {}
    for A, d in terms:
        if sx != PAD and sy != PAD:
            row[("L", A, d)] = 1
        if sx != 0 and sy != 0 and d == 0:
            row[("P", 0, 0)] = 1
        if sx != 0 and sy != PAD and d > 0 and d % D == 0:
            row[("P", 0, d // D)] = 1
        if sy != 0 and sx != PAD and d < 0 and d % A == 0:
            row[("P", -d // A, 0)] = 1
    for x, y in excluded:
        point = ("P", x, y)
        if x and y:
            assert any(D*y == A*x + d for A, d in terms)
            row[point] = -1
        else:
            assert row.pop(point) == 1
    return row


def add_row(row, basis, binary):
    row = dict(row)
    while row:
        col = min(row)
        if col not in basis:
            if binary:
                basis[col] = dict.fromkeys(row, 1)
            else:
                basis[col] = {c: Fraction(v, row[col]) for c, v in row.items()}
            return
        if binary:
            for c in basis[col]:
                if c in row:
                    del row[c]
                else:
                    row[c] = 1
        else:
            multiplier = row[col]
            for c, v in basis[col].items():
                value = row.get(c, 0) - multiplier * v
                if value:
                    row[c] = value
                else:
                    row.pop(c, None)


def ranks(a, b, q, t, kill):
    D = 1 << t
    exc = forbidden(a, b, t) if kill else frozenset()
    start = (0, 0, forms(a, b, t), exc)
    digits = tuple(range(q))
    symbols = {0: digits, 1: digits + (PAD,), PAD: (PAD,)}
    seen, todo = {start}, deque([start])
    rat, two = {}, {}
    while todo:
        state = todo.popleft()
        coeff = coordinates(state, D)
        if not coeff:
            continue
        add_row(coeff, rat, False)
        add_row(coeff, two, True)
        for u, v in product(symbols[state[0]], symbols[state[1]]):
            if u == v == PAD:
                continue
            dest = advance(state, u, v, q, D)
            if dest is not None and dest not in seen:
                seen.add(dest)
                todo.append(dest)
    # Positive and negative direct evaluations, independent of elimination.
    for n in range(1, 65):
        raw = run(n, a, b, t)
        live = not kill or all(run(n, a, b, i) != 1 for i in range(t + 1))
        for m in (raw, raw + 1):
            x, y, state = n, m, start
            while state is not None and (x or y):
                state = advance(state, key(x, q), key(y, q), q, D)
                x, y = x // q, y // q
            accepted = state is not None and ("P", 0, 0) in coordinates(state, D)
            assert accepted == (live and m == raw)
    slopes = sorted(set(A for A, _ in start[2]))
    lower = sum(A + D - 1 for A in slopes)
    if a == 1:
        lower += (D - 1) // q
    assert lower <= len(two) <= len(rat)
    return {"Q": len(rat), "F2": len(two), "lower": lower,
            "residual_states_examined": len(seen), "exceptions": len(exc)}


def tails(a, b, k=9):
    residues, products = set(), forms(a, b, k)
    max_extra = 0
    for r in range(1 << k):
        A, c, h = 1, 0, 0
        for i in range(k):
            z = A * ((r >> i) & 1) + c
            c = step(z, a, b)
            if z % 2:
                h += 1
                A *= a
            assert c // A <= b
            if b < a:
                assert 0 <= c < A
            max_extra = max(max_extra, c // A)
        assert (A, (c << k) - A*r) in products
        residues.add(h)
        for x in (1, 2, 7, 109):
            assert run((x << k) + r, a, b, k) == A*x + c
    assert len(residues) == k + 1
    return {"a": a, "b": b, "width": k, "prefixes": 1 << k,
            "distinct_slopes": 1 if a == 1 else len(residues),
            "maximum_extra_carry": max_extra}


def high_padding(a, b, t=6):
    D = 1 << t
    assert a > b
    cases = 0
    for n in range(1, 2049):
        digits, x = [], n
        while x:
            x, d = divmod(x, a)
            digits.append(d)
        quotient = residue = 0
        for d in reversed(digits):
            y, residue = divmod(a * residue + d, D)
            quotient = a * quotient + y
        h = 0
        for _ in range(t):
            h += residue % 2
            residue = step(residue, a, b)
        assert 0 <= residue < a**h
        assert quotient * a**h + residue == run(n, a, b, t)
        cases += 1
    block = a
    while block < D:
        block *= a
    assert len({(r * block) // D for r in range(D)}) == D
    return {"a": a, "b": b, "t": t, "inputs": cases, "minor_size": D}


def checks():
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    table = []
    cases = [(1, 1, 7), (1, 3, 5), (3, 1, 5), (5, 1, 4),
             (21, 1, 2), (3, 3, 4), (3, 11, 4)]
    for a, b, limit in cases:
        for t in range(1, limit + 1):
            for q in (2, 3, 10):
                table.append({"a": a, "b": b, "q": q, "t": t,
                              "full": ranks(a, b, q, t, False),
                              "killed": ranks(a, b, q, t, True)})
    return {"rank_table": table, "tails": [tails(a, b) for a, b, _ in cases],
            "high_padding": [high_padding(a, b) for a, b, _ in cases if b < a]}


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="Replace the saved table.")
    args = parser.parse_args()
    report = checks()
    data = (json.dumps(report, indent=2, sort_keys=True) + "\n").encode("utf-8")
    if args.write:
        OUT.write_bytes(data)
    elif OUT.read_bytes() != data:
        raise SystemExit("Results differ from the saved table.")
    print(len(report["rank_table"]), "parameter rows verified")
