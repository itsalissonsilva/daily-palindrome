"""Exact classification and regression checks for controlled digit replacement."""
import argparse
from collections import Counter
from copy import deepcopy
from functools import cache
from itertools import combinations, product
import json
from pathlib import Path

from check import verify
from model import Machine, Solution, digits, tropical_matrices, read


def machine(states, delta, rule):
    rules = {}
    for p, d, z in product(range(states), range(len(delta[0])), range(len(delta))):
        rules[p,d,z] = ((p, ()),) if d == z == 0 else tuple(rule(p, d, z))
    return Machine(states, delta, rules)


def binary(entries):
    return machine(2, ((0, 1), (1, 1)),
                   lambda p, d, z: entries[p] if d else ((1-p, ()),))


def parity_system(words):
    # The summary of a nonempty tail records parity of its canonical length.
    return machine(1, ((0, 1), (2, 2), (1, 1)),
                   lambda p, d, z: [(0, words[z] if d else ())])


def controls():
    finish = ((1, ()),)
    reset = ((0, ()),)
    push = ((1, (1, 1)),)
    return {
        "switch_and_finish": binary((push, finish)),
        "second_child_loop": binary((push, reset)),
        "weak_only": binary((push, finish+reset)),
        "return_by_parity": parity_system(((), (1, 1), ())),
        "zero_scan": parity_system(((), (1, 0), ())),
        "padding": parity_system(((0, 0), (), ())),
        "positive_tail_zero": machine(1, ((0, 1), (1, 1)),
                                      lambda p, d, z: [(0, (1,) if not d else ())]),
        "escape": binary((((0, (1, 1)),), finish)),
    }


def check_examples():
    proofs = {}
    for name, m in controls().items():
        sol = Solution(m)
        cert = sol.certificate()
        verify(cert, m.plain())
        proofs[name] = cert
        if name == "weak_only":
            assert sol.status == "weak_only" and sol.times(0, 2) is None
            assert m.integer_edges(0, 2) == ((1, 4),)
            assert set(m.integer_edges(1, 4)) == {(0, 2), (1, 2)}
        elif name == "second_child_loop":
            assert sol.status == "some_without_return"
            assert m.integer_edges(0, 2) == ((1, 4),)
            assert m.integer_edges(1, 4) == ((0, 2),)
        elif name == "escape":
            assert sol.times(0, 2) is None and sol.times(1, 2) == 1
            for t in range(1, 100):
                assert m.integer_edges(0, 2**t) == ((0, 2**(t+1)),)
        elif name == "return_by_parity":
            assert sol.times(0, 4) is None
            assert m.integer_edges(0, 4) == ((0, 8),)
            assert m.integer_edges(0, 8) == ((0, 4),)
        else:
            assert sol.status == "strong", name
            compare(sol, 128)
            if name == "padding":
                assert sol.times(0, 2) == 1
            if name == "switch_and_finish":
                assert sol.times(0, 2) == 3
    for name in ("weak_only", "switch_and_finish"):
        corrupt = deepcopy(proofs[name])
        if "cycle" in corrupt:
            h, i, path = corrupt["cycle"][0]
            corrupt["cycle"][0] = (h, i, (99,)+path[1:])
        else:
            corrupt["rows"][0][1][0] = (0, 19)
        try:
            verify(corrupt)
        except ValueError:
            pass
        else:
            raise AssertionError("corrupt certificate accepted")
    # Independently compiled graphs miss a path created by a mixed return.
    other = binary((((0, ()),), ((0, ()),)))
    left = Solution(controls()["switch_and_finish"])
    right = Solution(other)
    assert left.status == right.status == "strong"
    for h in left.graph:
        for g in left.graph[h].keys() | right.graph[h].keys():
            assert not left.graph[g] and not right.graph[g]
    combined = machine(2, ((0, 1), (1, 1)), lambda p, d, z:
                       tuple(dict.fromkeys(left.machine.rules[p,d,z]+other.rules[p,d,z])))
    combined_sol = Solution(combined)
    assert combined_sol.status == "weak_only"
    assert combined_sol.times(0, 2) is None
    proofs["mixed_cycle"] = combined_sol.certificate()
    verify(proofs["mixed_cycle"], combined.plain())
    assert proofs["mixed_cycle"]["kind"] == "cycle"
    return proofs


def compare(sol, limit):
    """Independent exhaustive integer branching on the positive controls."""
    m = sol.machine
    matrices, end = tropical_matrices(sol)

    @cache
    def reference(p, n):
        return 0 if n == 1 else 1+max(reference(*e) for e in m.integer_edges(p, n))

    largest = 0
    for p, n in product(range(m.states), range(1, limit+1)):
        actual = reference(p, n)
        assert actual == sol.times(p, n)
        assert actual == read(matrices, end, p, m.types-1, digits(n-1, m.q))
        largest = max(largest, actual)
    return largest


def grid():
    words = [s for k in range(3) for s in product(range(2), repeat=k)]
    actions = list(product(range(2), words))
    singles = list(combinations(actions, 1))
    doubles = list(combinations(actions, 2))
    for size, choices in enumerate((singles, singles+doubles), start=1):
        yield f"two_states_choices_through_{size}", (
            binary(pair) for pair in product(choices, repeat=2))
    yield "suffix_length_parity", (parity_system(ws) for ws in product(words, repeat=3))


def survey(machines):
    counts = Counter()
    behavior = Counter()
    compared = most = height = 0
    for m in machines:
        sol = Solution(m)
        counts[sol.status] += 1
        loops = sol.loops()
        behavior["+".join(loops) or "terminating"] += 1
        for item in loops.items():
            verify(sol.certificate(item), m.plain())
        if sol.status == "strong":
            verify(sol.certificate(), m.plain())
            most = max(most, compare(sol, 32))
            height = max(height, max(sol.height.values()))
            compared += m.states*32
    return dict(counts=dict(counts), behavior=dict(behavior),
                maps=sum(counts.values()), starts_checked=compared,
                max_observed_time=most, max_nilpotency_index=height)


def rank_example(P, S):
    """A determinant witness for the P*S + 1 dimension bound."""
    n = P*S
    radix = 2*n + 2
    # 0 for a zero digit, 1 for work, 2..n+1 prefix tags, n+2..2n+1 suffix tags.
    delta = tuple(tuple(0 if not z and not d else 1+(d-2) % S
                        for d in range(radix)) for z in range(S+1))

    def rule(p, d, z):
        if d < 2:
            return [(p, ())]
        tag, c = divmod((d-2) % n, S)
        if d < n+2:
            return [(tag, (1,) if z == c+1 else ())]
        return [(p, (1,) if p == tag else ())]
    sol = Solution(machine(P, delta, rule))
    matrices, end = tropical_matrices(sol)
    assert end == n and not sol.bad
    rows = [()] + [(2+i,) for i in range(n)]
    cols = [()] + [(2+n+i,) for i in range(n)]
    matrix = []
    for u in rows:
        row = []
        for v in cols:
            x = read(matrices, end, 0, S, u+v)
            y = 1+sum(d*radix**i for i, d in enumerate(u+v))
            assert x == sol.times(0, y)
            row.append(x)
        matrix.append(row)
    # Compute the tropical determinant and number of maximizing permutations.
    dp = {0: (0, 1)}
    for row in matrix:
        nxt = {}
        for mask, (score, paths) in dp.items():
            for j, v in enumerate(row):
                if mask & (1 << j):
                    continue
                code = mask | (1 << j)
                best, ties = nxt.get(code, (-1, 0))
                if score+v >= best:
                    nxt[code] = (score+v, paths + (ties if score+v == best else 0))
        dp = nxt
    assert list(dp.values()) == [(4*n, 1)]
    return dict(controls=P, tail_types=S, dimension=n+1, radix=radix, optimum=4*n,
                maximizers=1, minor=matrix)


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    options = parser.parse_args()
    report = {"certificates": check_examples(),
              "sharpness": [rank_example(p, s) for p, s in ((1, 1), (2, 2), (3, 4))],
              "grids": {name: survey(maps) for name, maps in grid()}}
    data = (json.dumps(report, indent=2, sort_keys=True)+"\n").encode("utf-8")
    output = Path(__file__).with_name("results.json")
    if options.check:
        if output.read_bytes() != data:
            raise SystemExit("Results differ from the stored data")
    else:
        output.write_bytes(data)
    print(report["grids"])


if __name__ == "__main__":
    main()
