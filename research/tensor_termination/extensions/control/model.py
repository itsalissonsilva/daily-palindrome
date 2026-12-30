"""Finite-control, low-digit replacement with a regular test of the higher digits.

Summary 0 means an empty or all-zero suffix. All other summaries must be
reachable. For each head the rule list is nonempty. Only padding costs zero.
"""
from dataclasses import dataclass
from itertools import product


def digits(x, q):
    s = []
    while x:
        x, d = divmod(x, q)
        s.append(d)
    return tuple(s)


def val(word, q):
    x = 0
    for d in reversed(word):
        x = q*x+d
    return x


@dataclass
class Machine:
    states: int
    delta: tuple
    rules: dict

    def __post_init__(self):
        self.q = len(self.delta[0])
        self.types = len(self.delta)
        self.heads = tuple(product(range(self.states), range(self.q), range(self.types)))
        if self.states < 1 or self.q < 2 or set(self.rules) != set(self.heads):
            raise ValueError("incomplete system")
        for z, row in enumerate(self.delta):
            if len(row) != self.q or any(not 0 <= x < self.types or
                                         (x == 0) != (z == d == 0) for d, x in enumerate(row)):
                raise ValueError("bad summary")
        self.rep = {0: ()}
        for _ in self.delta:
            for z in list(self.rep):
                for d, y in enumerate(self.delta[z]):
                    self.rep.setdefault(y, (d,)+self.rep[z])
        if len(self.rep) != self.types:
            raise ValueError("unreachable summary")
        self.steps = {}
        for h in self.heads:
            p, d, z = h
            if not self.rules[h]:
                raise ValueError("missing rule")
            if d == z == 0 and tuple(self.rules[h]) != ((p, ()),):
                raise ValueError("padding must pop")
            self.steps[h] = []
            for r, w in self.rules[h]:
                if r not in range(self.states) or any(i not in range(self.q) for i in w):
                    raise ValueError("invalid rule")
                self.steps[h].append((r, self.annotate(w, z)))

    def annotate(self, w, z=0):
        out = []
        for d in reversed(w):
            out.append((d, z))
            z = self.delta[z][d]
        return out[::-1]

    def type_of(self, word):
        z = 0
        for d in reversed(word):
            z = self.delta[z][d]
        return z

    def integer_edges(self, p, n):
        """Reference transitions without the summary graph or cost tables."""
        if n <= 1:
            return ()
        m, d = divmod(n-1, self.q)
        z = self.type_of(digits(m, self.q))
        return tuple((r, 1+m*self.q**len(u)+val(u, self.q)) for r, u in self.rules[p,d,z])

    def plain(self):
        return dict(states=self.states, delta=self.delta,
                    rules=[(h, self.rules[h]) for h in self.heads])


def extend(row, letter, weights):
    out = {}
    for p, cost in row.items():
        for r, extra in weights[(p, *letter)].items():
            out[r] = max(out.get(r, -1), cost+extra)
    return out


def compose(row, word, weights):
    for letter in word:
        row = extend(row, letter, weights)
    return row


def cost(h):
    return int(h[1:] != (0, 0))


class Solution:
    def __init__(self, machine):
        self.machine = machine
        # Each finite return fact records a rule and a path through older facts.
        self.returns = R = {h: {} for h in machine.heads}
        self.proofs = []
        while True:
            old = len(self.proofs)
            for h, choices in machine.steps.items():
                for index, (r, w) in enumerate(choices):
                    paths = {r: (r,)}
                    for letter in w:
                        paths = {t: path+(t,) for s, path in paths.items()
                                 for t in R[(s, *letter)]}
                    for t, path in paths.items():
                        if t not in R[h]:
                            R[h][t] = len(self.proofs)
                            self.proofs.append((h, t, index, path))
            if len(self.proofs) == old:
                break
        # A head calls a later symbol only after some return of its prefix.
        self.graph = G = {h: {} for h in machine.heads}
        self.flat = {h: {} for h in machine.heads}
        self.growing = {}
        for h, choices in machine.steps.items():
            for index, (r, w) in enumerate(choices):
                paths = {r: (r,)}
                for j, letter in enumerate(w):
                    for s, path in paths.items():
                        g = (s, *letter)
                        G[h].setdefault(g, (index, path))
                        if h[2] != 0 and j+1 < len(w):
                            self.growing[h, g] = (index, path)
                        else:
                            self.flat[h][g] = (index, path)
                    paths = {t: path+(t,) for s, path in paths.items()
                             for t in R[(s, *letter)]}
        # Sink elimination computes all safe heads and their exact costs.
        self.weights = W = {}
        self.height = {}
        while True:
            old = len(W)
            for h, choices in machine.steps.items():
                if h in W or not G[h].keys() <= W.keys():
                    continue
                row = {}
                for r, w in choices:
                    for t, length in compose({r: cost(h)}, w, W).items():
                        row[t] = max(row.get(t, -1), length)
                assert row and row.keys() == R[h].keys()
                W[h] = row
                self.height[h] = 1 + max((self.height[g] for g in G[h]), default=0)
            if len(W) == old:
                break
        self.bad = G.keys()-W.keys()
        self.status = ("strong" if not self.bad else "weak_only" if all(R.values())
                       else "some_without_return")

    def times(self, p, n):
        """Maximum actual steps, or None when an infinite choice path exists."""
        row = {p: 0}
        for letter in self.machine.annotate(digits(n-1, self.machine.q)):
            if any((s, *letter) in self.bad for s in row):
                return None
            row = extend(row, letter, self.weights)
        return max(row.values())

    def loops(self):
        """Keep one concrete witness for each attainable infinite behavior."""
        result = {}
        def way_back(start, target, graph):
            paths = {start: []}
            todo = [start]
            for h in todo:
                if h == target:
                    return paths[h]
                for g, (i, states) in graph[h].items():
                    if g in self.bad and g not in paths:
                        paths[g] = paths[h]+[(h, i, states)]
                        todo.append(g)
            return None
        for h in sorted(self.bad):
            for g, (i, states) in self.flat[h].items():
                if "cycle" not in result:
                    path = way_back(g, h, self.flat)
                    if path is not None:
                        result["cycle"] = [(h, i, states)]+path
        for (h, g), (i, states) in self.growing.items():
            if h in self.bad:
                path = way_back(g, h, self.graph)
                if path is not None:
                    result["escape"] = [(h, i, states)]+path
                    break
        assert bool(self.bad) == bool(result)
        return result

    def certificate(self, loop=None):
        if not self.bad:
            return dict(kind="strong", rules=self.machine.plain(),
                        rows=[(h, sorted(row.items())) for h, row in self.weights.items()])
        mode, path = loop or next(iter(self.loops().items()))
        return dict(kind=mode, rules=self.machine.plain(), facts=self.proofs,
                    cycle=path, tail=self.machine.rep[path[0][0][2]])


def tropical_matrices(solution):
    """Sparse max-plus reader of ordinary low-first digits. No annotations required."""
    m = solution.machine
    if solution.bad:
        raise ValueError("need a universally terminating table")
    index = lambda p, z: p*(m.types-1)+z-1
    end = m.states*(m.types-1)
    matrices = [{} for _ in range(m.q)]
    matrices[0][end, end] = 0
    for (p, d, z), row in solution.weights.items():
        x = m.delta[z][d]
        if not x:
            continue
        i = index(p, x)
        if z == 0:
            matrices[d][i, end] = max(row.values())
        else:
            for r, v in row.items():
                matrices[d][i, index(r, z)] = v
    return matrices, end


def read(matrices, end, p, s, word):
    row = {i: 0 for i in range(p*s, (p+1)*s)}
    row[end] = 0
    for d in word:
        nxt = {}
        for (i, j), v in matrices[d].items():
            if i in row:
                nxt[j] = max(nxt.get(j, -1), row[i]+v)
        row = nxt
    return row[end]
