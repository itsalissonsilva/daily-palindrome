"""Certify the loss of wave padding on a set of four-pair prefixes.

Run python -B -m research.tensor_drift from the project root.
The optional --export switch writes a table for the independent Rust search.
"""
import argparse
from pathlib import Path

from .tensor_wave import F, H, W, norm, step, wave


ROOT = (0, (7, 7, 10, 12))


def transitions(a, prefix):
    """Allow either reverse input from the omitted middle on each addition."""
    states = {tuple(wave(a, 9)) + prefix}
    for j in range(4):
        forward = int(W[a-1] >= 10) if not j else (F[a] >> (j-1)) & 1
        new = set()
        for x in states:
            left, _ = norm(x, forward)
            for bit in range(2):
                right, reverse = norm(x[::-1], bit)
                if not j:
                    right.append((W[a-1] + reverse) % 10)
                else:
                    assert reverse == (H[a] >> (j-1)) & 1
                new.add(tuple(p + q for p, q in zip(left, reversed(right))))
        states = new
    for x in states:
        k = next((i for i, u in enumerate(x) if u != W[(a+3+i) % 9]), len(x))
        assert 3 <= k <= 9
        yield k-9, ((a+3+k) % 9, x[k:k+4])


def certificate():
    """Generate reachable prefixes and verify an integer potential on every edge."""
    todo = [ROOT]
    edges = {ROOT: []}
    for v in todo:
        for d, w in sorted(transitions(*v)):
            assert len(w[1]) == 4 and w[1][0] != W[w[0]]
            if w not in edges:
                todo.append(w)
                edges[w] = []
            edges[v].append((d, w))
    assert len(edges) == 6504 and sum(map(len, edges.values())) == 55597
    h = dict.fromkeys(todo, 0)
    for _ in range(16):
        for v in reversed(todo):
            h[v] = max(h[v], max(4*d + 3 + h[w] for d, w in edges[v]))
    assert min(h.values()) == 0 and max(h.values()) == 7
    assert all(4*d + 3 + h[w] <= h[v] for v, successors in edges.items()
               for d, w in successors)
    return edges, h


def check(edges):
    """Match exact middle dynamics, including the shortest possible centers."""
    delays = []
    for a in range(9):
        c = []
        for n in range(12):
            if len(c) >= 8 and (a, tuple(c[:4])) in edges:
                delays.append(n)
                break
            a, c, _ = step(a, c)
    assert delays == [3, 3, 6, 3, 6, 3, 8, 5, 11]
    for (a, u), choices in edges.items():
        for center in ([], [0], [18]):
            b, result, d = step(a, list(u) + center + list(reversed(u)))
            assert len(result) >= 8 and (d, (b, tuple(result[:4]))) in choices
    return delays


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with Python assertions enabled')
    parser = argparse.ArgumentParser()
    parser.add_argument('--export', type=Path)
    args = parser.parse_args()
    graph, potential = certificate()
    print('Prefixes, outputs, maximum potential', len(graph), sum(map(len, graph.values())),
          max(potential.values()))
    print('Entry times for the nine empty cores', check(graph))
    if args.export:
        with args.export.open('w', encoding='ascii') as fh:
            for a, p in sorted(graph):
                print(a, *p, file=fh)
