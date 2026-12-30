"""Directed infinite cliques for deterministic synchronous word relations.

The input alphabet excludes None, which pads a shorter first word. Domain
checks, if needed, belong to the supplied relation. No state bound or
maximum word length is used in the decision.
"""
from collections import deque
from dataclasses import dataclass


@dataclass(frozen=True)
class Comb:
    u: tuple
    v: tuple
    w: tuple

    def word(self, i):
        return self.u + self.v*i + self.w


def run(delta, state, x, y):
    if len(x) > len(y):
        raise ValueError("only nondecreasing lengths needed")
    for i, b in enumerate(y):
        state = delta(state, x[i] if i < len(x) else None, b)
    return state


def clique(alphabet, start, delta, accept):
    """Return u,v,w for the clique u v^i w or None. Assumes finite DFA."""
    alphabet = tuple(alphabet)
    if None in alphabet:
        raise ValueError("None is padding")
    prefixes = {start: ()}
    states = [start]
    for q in states:
        for a in alphabet:
            r = delta(q, a, a)
            if r not in prefixes:
                prefixes[r] = prefixes[q] + (a,)
                states.append(r)
    # The mixed state is reachable with the shorter tape padded at the end.
    mixed = set(states)
    pending = list(states)
    for q in pending:
        for b in alphabet:
            for a in alphabet:
                r = delta(q, a, b)
                if r not in mixed:
                    mixed.add(r)
                    pending.append(r)
    ends = list(mixed)
    for q in ends:
        for b in alphabet:
            r = delta(q, None, b)
            if r not in mixed:
                mixed.add(r)
                ends.append(r)
    for q, u in prefixes.items():
        for r in ends:
            # Tracks read (v,v), (padded w,v), (padding,v), (padding,w).
            root = (q, q, r, r, False)
            seen = {root}
            todo = deque([(root, (), ())])
            while todo:
                (d, m, p, f, pad), v, w = todo.popleft()
                if pad and (d, m, p) == (q, r, r) and accept(f):
                    return Comb(u, v, w)
                for b in alphabet:
                    e, h = delta(d, b, b), delta(p, None, b)
                    for a in ((None,) if pad else (None,)+alphabet):
                        child = (e, delta(m, a, b), h,
                                 f if a is None else delta(f, None, a),
                                 a is None)
                        if child not in seen:
                            seen.add(child)
                            todo.append((child, v+(b,), w if a is None else w+(a,)))
    return None


def cut_order(bit):
    """DFA for comparisons of low decimal residues with a common cut.

    The symbols are digits in units-first order, a marker '|', then any
    number of digits. The part before the marker must be nonempty.
    """
    def delta(q, a, b):
        if q == 'bad':
            return q
        if q == 'done':
            return 'bad' if '|' in (a, b) else q
        if a == '|' or b == '|':
            return 'done' if a == b and q == 1-2*bit else 'bad'
        if a is None:
            return 'bad'
        return (int(b > a)-int(b < a)) if a != b else q
    return 0, delta, lambda state: state == 'done'


def cut_control():
    for bit in (0, 1):
        spec = cut_order(bit)
        assert clique(tuple(range(10))+('|',), *spec) is None
    # Forgetting the marker admits arbitrarily increasing integers.
    def cmp(q, a, b):
        return 1 if a is None else (q if a == b else (1 if a < b else -1))
    positive = clique((1, 2), 0, cmp, lambda q: q == 1)
    assert positive is not None
    return positive


if __name__ == '__main__':
    print(cut_control())
