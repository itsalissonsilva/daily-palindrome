"""Weighted interval composition over all positions of a fixed-width field."""
from functools import lru_cache
from pathlib import Path
import json
import sys

# A weight is (shortest, longest). Only the upper end may be unbounded.
INF = -1
SOURCE, ANY, HALT, PAIR = -1, -2, -3, -4
P, A, B, TRAP, EXIT = range(5)
K = 5
PORTS = 2*K
MID = 2*PORTS
ZERO = (0, 0)
UNIT = (1, 1)


def require(test, message):
    if not test:
        raise ValueError(message)


def put(edges, i, j, cost):
    if (i, j) in edges:
        a, b = edges[i, j]
        c, d = cost
        cost = min(a, c), INF if INF in (b, d) else max(b, d)
    edges[i, j] = cost


def reduce_edges(edges, count, capped):
    """Eliminate internal vertices. A positive return can be repeated indefinitely."""
    for k in range(MID, MID+count):
        loop = edges.pop((k, k), ZERO)[1] != 0
        left = [(i, v) for (i, j), v in edges.items() if j == k]
        right = [(j, v) for (i, j), v in edges.items() if i == k]
        for i, _ in left:
            del edges[i, k]
        for j, _ in right:
            del edges[k, j]
        for i, (a, b) in left:
            for j, (c, d) in right:
                put(edges, i, j, (a+c, INF if loop or INF in (b, d) else b+d))
    if capped:
        return tuple(sorted((i, j, (min(a, 1), min(b, 1)))
                            for (i, j), (a, b) in edges.items()))
    return tuple(sorted((i, j, cost) for (i, j), cost in edges.items()))


@lru_cache(None)
def join(left, right, capped):
    edges = {}
    for side, segment in enumerate((left, right)):
        for i, j, v in segment:
            # Rightward ports are numbered 0..K-1, leftward K..2K-1.
            if i >= 0 and (i < K) == bool(side):
                i += MID
            if j >= 0 and (j-PORTS < K) != bool(side):
                j = MID+j-PORTS
            put(edges, i, j, v)
    return reduce_edges(edges, PORTS, capped)


@lru_cache(None)
def close(segment):
    edges = {}
    for i, j, cost in segment:
        put(edges, i if i < 0 else MID+i, j if j < 0 else MID+j-PORTS, cost)
    return {j: c for i, j, c in reduce_edges(edges, PORTS, False) if i == SOURCE}


def advance(q, bit):
    # Classify leading patterns for 0, half, quarter, and presence of 11.
    tag, prev = q
    trans = {"e": ("0", "half"), "0": ("z", "quarter"),
             "z": ("z", "other"), "half": ("half", "other"),
             "quarter": ("quarter", "other"), "other": ("other", "other")}
    return trans[tag][bit], (2 if prev == 2 or prev == bit == 1 else bit)


def guards():
    states = [("e", 0)]
    for q in states:
        for bit in (0, 1):
            child = advance(q, bit)
            if child not in states:
                states.append(child)
    return [(states.index(advance(q, 0)), states.index(advance(q, 1)), q)
            for q in states]


TREE = guards()


def leaf(q, marks, mixed, capped):
    tag, prev = q
    edges = {}
    if marks & 1:
        put(edges, SOURCE, MID+P, ZERO)
    for p in range(K):
        put(edges, p, MID+p, ZERO)
        put(edges, K+p, MID+p, ZERO)
        put(edges, MID+p, ANY, ZERO)
    for p in (EXIT, P):
        if p == EXIT or tag in ("e", "0", "z"):
            put(edges, MID+p, HALT, ZERO)
            if marks & 2:
                put(edges, MID+p, PAIR, ZERO)
    if tag not in ("e", "0", "z"):
        if mixed or prev == 2:
            put(edges, MID+P, PORTS+P, UNIT)
        if prev != 2:
            put(edges, MID+P, PORTS+K+A, UNIT)
        if mixed:
            put(edges, MID+P, MID+EXIT, UNIT)
            if tag == "half":
                put(edges, MID+P, MID+TRAP, UNIT)
            if tag == "quarter":
                put(edges, MID+P, MID+P, UNIT)
    put(edges, MID+A, PORTS+B, UNIT)
    put(edges, MID+B, PORTS+P, UNIT)
    put(edges, MID+TRAP, MID+TRAP, UNIT)
    return reduce_edges(edges, K, capped)


def initial(mixed, capped):
    return tuple(leaf(q, m, mixed, capped) for _, _, q in TREE for m in range(4))


def transition(state, bits, capped):
    return tuple(join(state[4*l+(m & ~bits)], state[4*r+(m & bits)], capped)
                 for l, r, _ in TREE for m in range(4))


def run(state, x, y, width):
    for i in range(width):
        state = transition(state, ((x >> i) & 1) | (((y >> i) & 1) << 1), False)
    return close(state[3])


def classify(costs):
    return (HALT in costs, costs[ANY][1] != INF, PAIR in costs,
            HALT in costs and costs[HALT][1] == INF)


def compile_finite(mixed):
    nodes = [initial(mixed, True)]
    index = {nodes[0]: 0}
    table = []
    for node in nodes:
        row = []
        for bits in range(4):
            nxt = transition(node, bits, True)
            if nxt not in index:
                index[nxt] = len(nodes)
                nodes.append(nxt)
            row.append(index[nxt])
        table.append((tuple(row), classify(close(node[3]))))
    return table


def reference(x, n, mixed):
    """Sets of reachable configurations at each time, independently of intervals."""
    layer = frozenset([(x, P)])
    first, last, seen = {}, {}, {}
    t = 0
    while layer not in seen:
        seen[layer] = t
        nxt = set()
        for a, p in layer:
            first.setdefault(ANY, t)
            last[ANY] = t
            if p == EXIT or (p == P and a == 0):
                for goal in (HALT, a):
                    first.setdefault(goal, t)
                    last[goal] = t
            elif p == P:
                detour = not (a & (a >> 1))
                if mixed or not detour:
                    nxt.add(((a+1) % n, P))
                if detour:
                    nxt.add(((a-1) % n, A))
                if mixed:
                    nxt.add((a, EXIT))
                    if 2*a == n:
                        nxt.add((a, TRAP))
                    if 4*a == n:
                        nxt.add((a, P))
            elif p == TRAP:
                nxt.add((a, TRAP))
            else:
                nxt.add(((a+1) % n, B if p == A else P))
        t += 1
        layer = frozenset(nxt)
    return {g: (v, INF if last[g] >= seen[layer] else last[g]) for g, v in first.items()}


def predicted(x, y, n):
    return True, (x == 0 or 2*x > n), (y == 0 or 0 < x <= y), (0 < 4*x <= n)


def proof_by_product(table, mixed):
    """Check the closed formulas at every width using low-bit-first comparisons."""
    start = (0, True, True, 0, 0, 0)
    todo = [start]
    seen = {start}
    for s, xzero, yzero, cmp, prev, top in todo:
        weak, strong, reaches, pump = table[s][1]
        if mixed:
            # Capped lower prefix information for x > 2^(L-1) and x <= 2^(L-2).
            expect = (True, xzero or top == 2, yzero or (not xzero and cmp <= 0),
                      not xzero and top == 0 and prev != 2)
        else:
            expect = True, True, yzero, False
        require((weak, strong, reaches, pump) == expect, "formula mismatch")
        for idx in range(4):
            a, b = idx & 1, idx >> 1
            nxt = (table[s][0][idx], xzero and not a, yzero and not b,
                   a-b if a != b else cmp, top, a*(1+int(not xzero)))
            if nxt not in seen:
                seen.add(nxt)
                todo.append(nxt)
    return len(seen)


def fib(k):
    a, b = 0, 1
    for _ in range(k):
        a, b = b, a+b
    return a


def replay(mixed):
    dfa = compile_finite(mixed)
    checked = proof_by_product(dfa, mixed)
    start = initial(mixed, False)
    tests = 0
    level = {(0, 0): start}
    for width in range(6):
        n = 1 << width
        for x in range(n):
            raw = reference(x, n, mixed)
            for y in range(n):
                cost = close(level[x, y][3])
                expect = {k: raw[k] for k in (ANY, HALT) if k in raw}
                if y in raw:
                    expect[PAIR] = raw[y]
                require(cost == expect, (width, x, y, cost, expect))
                if mixed:
                    require(classify(cost) == predicted(x, y, n), "formula")
                tests += 1
        if width < 5:
            level = {(x+n*(bits & 1), y+n*(bits >> 1)): transition(z, bits, False)
                     for (x, y), z in level.items() for bits in range(4)}
    large = {}
    for L in (10, 50, 100):
        n = 1 << L
        actual = run(start, 1, 0, L)[HALT]
        exact = n+2*fib(L+2)-3
        require(actual == ((1, INF) if mixed else (exact, exact)), "long word")
        large[L] = ["unbounded" if x == INF else x for x in actual]
    return dict(dfa_states=len(dfa), product_states=checked, pair_tests=tests,
                from_one_min_max=large, transitions_and_outputs=dfa)


def check_choice():
    """Two deterministic passes with one initial nondeterministic choice."""
    sample = []
    real, imag = 1, 0
    for n in range(1, 10):
        real, imag = 2*real-imag, real+2*imag
        counts = [0, 0]
        for x in range(4**n):
            # Read pairs. 00 and 01 are neutral, 10 rotates, 11 annihilates.
            turn = 0
            for j in range(n):
                code = (x >> (2*j)) & 3
                if code == 3:
                    break
                turn = (turn + int(code == 2)) % 4
            else:
                if turn % 2 == 0:
                    counts[turn//2] += 1
        require(counts[0]-counts[1] == real, "choice difference")
        require(sum(counts) == (3**n+1)//2, "choice sum")
        sample.append(dict(pairs=n, times=[1+4**n+a for a in counts]))
    return sample


def main():
    report = dict(guard_states=len(TREE), deterministic=replay(False), mixed=replay(True),
                  choice=check_choice())
    data = json.dumps(report, sort_keys=True, indent=2)+"\n"
    path = Path(__file__).with_name("results.json")
    if sys.argv[1:] == ["--write"]:
        path.write_text(data, encoding="utf-8", newline="\n")
    else:
        require(len(sys.argv) == 1, "unexpected argument")
        require(path.read_text(encoding="utf-8") == data, "saved results differ")
    for k in ("deterministic", "mixed"):
        print(k, {a:b for a,b in report[k].items() if a != "transitions_and_outputs"})


if __name__ == "__main__":
    main()
