"""Exact rank synthesis for finite return graphs with fixed residue guards.

An edge is (source, target, parity, allowed residue pairs). Use None as
the last component for an unrestricted guard. Boundary states mark cuts.
Run this file directly for examples. No file is written.
"""

from fractions import Fraction as F
from math import lcm, gcd
from collections import deque
import json


def reachable(vertices, adjacency):
    done = set(vertices)
    queue = deque(done)
    while queue:
        for v in adjacency[queue.popleft()]:
            if v not in done:
                queue.append(v)
                done.add(v)
    return done


def trim(modulus, cuts, rules):
    if modulus <= 0 or not cuts:
        raise ValueError("A positive modulus and a return label are required")
    m = lcm(modulus, 2)
    boundaries = {(p, r) for p in cuts for r in range(m)}
    graph = {u: set() for u in boundaries}
    incoming = {u: set() for u in boundaries}
    for p, t, d, allowed in rules:
        if d not in (0, 1):
            raise ValueError("Use parity zero or one")
        for r in range(d, m, 2):
            y = (3 * r + 1) // 2 if d else r // 2
            for s in (y % m, (y + m // 2) % m):
                if allowed is not None and (r % modulus, s % modulus) not in allowed:
                    continue
                u, v = (p, r), (t, s)
                graph.setdefault(u, set()).add(v)
                graph.setdefault(v, set())
                incoming.setdefault(v, set()).add(u)
                incoming.setdefault(u, set())
    live = reachable(boundaries, graph) & reachable(boundaries, incoming)
    return m, {u: sorted(graph[u] & live) for u in sorted(live)}


def expanding(graph):
    """Maximum odd count for each length and endpoint finds a closed witness."""
    for start in graph:
        row = {start: (0, [start])}
        for k in range(1, len(graph) + 1):
            nxt = {}
            for u, (h, path) in row.items():
                val = h + (u[1] % 2)
                for v in graph[u]:
                    if v not in nxt or nxt[v][0] < val:
                        nxt[v] = val, path + [v]
            row = nxt
            if start in row and 3 ** row[start][0] >= 2**k:
                return row[start][1]
            if not row:
                break
    return None


def synthesize(modulus, cuts, rules):
    m, graph = trim(modulus, cuts, rules)
    bad = expanding(graph)
    if bad:
        return dict(modulus=m, possible=False, cycle=bad, states=len(graph))
    denominator = 2
    while True:
        a = 1 + F(1, denominator)
        w = {u: F(1) for u in graph}
        for _ in range(len(graph)):
            new = {u: max([F(1)] + [a * F(3 if u[1] % 2 else 1, 2) * w[v]
                                     for v in graph[u]]) for u in graph}
            if new == w:
                break
            w = new
        else:
            denominator *= 2
            continue
        break
    scale = lcm(*(v.denominator for v in w.values()))
    w = {u: int(v * scale) for u, v in w.items()}
    divisor = gcd(*w.values())
    w = {u: z // divisor for u, z in w.items()}
    for u in graph:
        for v in graph[u]:
            assert a * (3 if u[1] % 2 else 1) * w[v] <= 2 * w[u]
    lower = min(w.values())
    upper = max(w.values())
    factor = (1 + 1 / a) / 2
    cutoff = int(F(upper, 2 * lower) / (1 - 1/a) / (factor - 1/a))
    return dict(modulus=m, possible=True, states=len(graph), scale=str(a),
                ratio=str(factor), threshold=cutoff,
                weights=[[u[0], u[1], z] for u, z in w.items()])


def examples():
    even = ("C", "C", 0, None)
    odd = ("C", "C", 1, None)
    partial = ("C", "C", 1, {(1, 0), (1, 2)})
    # A two-step return with parity 10.
    pair = [("C", "I", 1, None), ("I", "C", 0, None)]
    # This expanding loop cannot reach a cut and must be pruned.
    dead = [("C", "X", 1, None), ("X", "X", 1, None)]
    tables = dict(unrestricted=(1, [even, odd]), compensated=(4, [even, partial]),
                  pair=(1, pair), spurious=(1, pair + dead),
                  odd_modulus=(3, [("C", "C", 1, {(0, 2)})]))
    ans = {name: synthesize(m, ["C"], rules) for name, (m, rules) in tables.items()}
    assert all(row["possible"] == (key != "unrestricted") for key, row in ans.items())
    assert ans["pair"] == ans["spurious"]
    return ans


if __name__ == "__main__":
    print(json.dumps(examples(), indent=2))
