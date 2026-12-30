"""Exact binary automaton checks for odd-step preimages of an avoiding cycle."""

from collections import deque
from functools import lru_cache
import argparse
import json
from fractions import Fraction
from math import factorial
from pathlib import Path


CORE = (13, 33, 83)
OUT = Path(__file__).with_name("results.json")
LIMIT = 8192


def odd_part(n):
    assert n > 0
    return n // (n & -n)


def odd_step(n):
    return odd_part(5 * odd_part(n) + 1)


class Basin:
    """Stream low bits through d copies of x -> 5 odd_part(x) + 1."""

    def __init__(self, depth, core=CORE):
        self.start = ((None,) * depth, "")
        self.words = {bin(x)[2:][::-1] for x in core}
        self.prefixes = {w[:i] for w in self.words for i in range(len(w) + 1)}

    @lru_cache(None)
    def read(self, state, bit):
        carries, suffix = state
        updated = []
        for c in carries:
            if c is None and bit == 0:
                updated.append(None)
                continue
            if c is None:
                c = 1
            carry, bit = divmod(5 * bit + c, 2)
            assert 0 <= carry <= 4
            updated.append(carry)
        if suffix or bit:
            suffix += str(bit)
            if suffix not in self.prefixes:
                suffix = "#"
        return tuple(updated), suffix

    @lru_cache(None)
    def finish(self, state):
        # A stage needs at most three further zero bits after its true input.
        for _ in range(3 * len(self.start[0]) + 1):
            if not any(state[0]):
                return state[1] in self.words
            state = self.read(state, 0)
        raise AssertionError("The carry flush exceeded its proved bound.")

    def accepts(self, n):
        state = self.start
        for ch in bin(n)[2:][::-1]:
            state = self.read(state, int(ch))
        return self.finish(state)


def inclusion(depth, core=CORE):
    """Test S_d subset S_(d+1) on all odd inputs, retaining a witness on failure."""
    left, right = Basin(depth, core), Basin(depth + 1, core)
    queue = deque([(left.start, right.start, 0, 0)])
    seen = set()
    edges = 0
    while queue:
        l, r, n, length = queue.popleft()
        for bit in ((1,) if length == 0 else (0, 1)):
            edges += 1
            l2, r2 = left.read(l, bit), right.read(r, bit)
            x = n + (bit << length)
            # A positive canonical word ends in 1 when read from the low end.
            if bit and left.finish(l2) and not right.finish(r2):
                return {"failure": x}
            if (l2, r2) not in seen:
                seen.add((l2, r2))
                queue.append((l2, r2, x, length + 1))
    return {"reachable_pairs": len(seen), "edges_checked": edges}


def kernel_checks(p, max_k=4):
    """Replay the inverse descent for every nonzero unit offset."""
    checks, largest = 0, 0
    for k in range(1, max_k + 1):
        for r in range(1, p**k):
            if r % p == 0:
                continue
            R, E = r, 0
            for j in range(k, 1, -1):
                t = next(t for t in range(1, 2 * p - 1)
                         if ((R << t) - 1) % p == 0 and ((R << t) - 1) % (p*p))
                R, E = ((R << t) - 1) // p, E + t
                assert R > 0 and R % p and R % 2 and R < p**(j-1) << E
                largest = max(largest, t)
            d, u = divmod(R, p)
            assert 0 <= d < 1 << E and 0 < u < p
            # Reverse each affine substitution directly at several starts.
            for n in (0, 1, 7, 101):
                x = p * ((n << E) + d) + u
                for _ in range(E):
                    assert x % p
                    x = (p*x + 1) // 2 if x & 1 else x // 2
                assert x == p**k * n + r
            checks += 1
    return {"p": p, "max_exponent": max_k, "offsets": checks, "largest_t": largest}


def count_coefficient(depth):
    """Enumerate all admissible exponent vectors in a full period."""
    if depth == 0:
        return {"period": 1, "vectors_per_target": 1, "coefficient": str(len(CORE))}
    period = 4 * 5**(depth - 1)
    counts = []
    for y in CORE:
        frontier = [y]
        for j in range(depth):
            successors = []
            for x in frontier:
                for t in range(1, period + 1):
                    z, remainder = divmod((x << t) - 1, 5)
                    if remainder == 0 and (j + 1 == depth or z % 5):
                        successors.append(z)
            frontier = successors
        counts.append(len(frontier))
    assert len(set(counts)) == 1
    coeff = Fraction(sum(counts), period**depth * factorial(depth + 1))
    assert coeff == Fraction(len(CORE), 4 * 5**(depth - 1) * factorial(depth + 1))
    return {"period": period, "vectors_per_target": counts[0], "coefficient": str(coeff)}


def run():
    if not __debug__:
        raise RuntimeError("Enable assertions for the verification.")
    assert [odd_step(x) for x in CORE] == [33, 83, 13]
    rows = []
    for depth in range(4):
        machine = Basin(depth)
        assert not machine.accepts(1)
        check = inclusion(depth)
        assert "failure" not in check
        count, new_odd = 0, []
        for n in range(1, LIMIT + 1):
            x, first = odd_part(n), None
            for j in range(depth + 1):
                if x in CORE:
                    first = j
                    break
                x = odd_step(x)
            assert machine.accepts(n) == (first is not None)
            if first is not None:
                count += 1
                if n % 2 and first == depth:
                    new_odd.append(n)
        assert new_odd
        rows.append({"depth": depth, "accepted": count, **count_coefficient(depth),
                     "new_odd_starts": new_odd, **check})
    control = inclusion(0, (13, 33))
    assert control == {"failure": 33}
    return {"odd_cycle": CORE, "limit": LIMIT, "basins": rows,
            "missing_83_control": control, "kernel_checks": [kernel_checks(p) for p in (3, 5)]}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="Compare without writing.")
    args = parser.parse_args()
    data = (json.dumps(run(), indent=2, sort_keys=True) + "\n").encode("utf-8")
    if args.check:
        if data != OUT.read_bytes():
            raise SystemExit("Reproduction mismatch.")
    else:
        OUT.write_bytes(data)
    print(data.decode("utf-8"))
