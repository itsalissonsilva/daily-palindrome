"""Fast hits in every residue class. All tuples use the units digit first."""
import argparse
from collections import Counter
from functools import cache
from math import gcd
import json
from pathlib import Path

OUTPUT = Path(__file__).with_name("progressions.json")


@cache
def parameters(base, modulus):
    m, k = modulus, 0
    while (g := gcd(base, m)) > 1:
        m //= g
        k += 1
    k = max(1, k)
    assert (base**k) % (modulus//m) == 0
    # Store one subset per represented residue, using each switch at most once.
    choices = {0: ()}
    for j in range(m-1):
        i = k+1+2*j
        v = pow(base, i, m)
        for u, chosen in list(choices.items()):
            choices.setdefault((u+v) % m, chosen+(i,))
        assert len(choices) >= j+2
        if len(choices) == m:
            break
    assert len(choices) == m
    return k, m, choices


def witness(base, modulus, residue, width=None):
    if base < 2 or modulus < 1:
        raise ValueError("invalid radix or modulus")
    k, m, choices = parameters(base, modulus)
    minimum = 2*(k+2*m)
    if width is None:
        width = minimum
    if width < minimum:
        raise ValueError("width below the uniform construction bound")
    low = residue % modulus
    overflow = low % base == base-1
    d = [0]*width
    for i in range(width//2):
        if i < k:
            low, d[i] = divmod(low, base)
        switch = k+1 <= i <= k+2*m-3 and (i-k) % 2 == 1
        d[width-1-i] = 1 if i == 0 else (
            0 if switch and not overflow else base-1-d[i])
    if width % 2 and overflow:
        d[width//2] = base//2
    total = 0
    for a in reversed(d):
        total = base*total + a
    for i in choices[(residue-total) % m]:
        d[i] = 1
    return tuple(d)


def arithmetic(n, base):
    back, t = 0, n
    while t:
        t, d = divmod(t, base)
        back = base*back + d
    return n == back, n+back


def test():
    counts, max_width = Counter(), 0
    for b in range(2, 17):
        for M in range(1, 33):
            k, m, _ = parameters(b, M)
            for L in (2*(k+2*m), 2*(k+2*m)+1):
                max_width = max(max_width, L)
                for r in range(M):
                    word = witness(b, M, r, L)
                    n = sum(d*b**i for i, d in enumerate(word))
                    assert n % M == r and b**(L-1) <= n < b**L
                    pal, n1 = arithmetic(n, b)
                    assert not pal
                    pal1, n2 = arithmetic(n1, b)
                    steps = 1 if pal1 else 2
                    assert steps == 1 + (r % b == b-1)
                    assert pal1 or arithmetic(n2, b)[0]
                    counts[steps] += 1
    examples = []
    for b, M, r in ((2, 16, 15), (10, 1000, 196), (10, 100, 19), (10, 63, 22)):
        word = witness(b, M, r)
        n = sum(d*b**i for i, d in enumerate(word))
        path = [n]
        while not arithmetic(path[-1], b)[0]:
            assert len(path) < 3
            path.append(arithmetic(path[-1], b)[1])
        examples.append(dict(base=b, period=M, residue=r, path_in_decimal=path))
    return dict(bases=[2, 16], moduli=[1, 32], cases=sum(counts.values()),
                first_hits=dict(counts), max_width=max_width, examples=examples)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    result = test()
    data = (json.dumps(result, indent=2, sort_keys=True) + "\n").encode("utf-8")
    if parser.parse_args().check:
        if OUTPUT.read_bytes() != data:
            raise SystemExit("Stored results differ.")
    else:
        OUTPUT.write_bytes(data)
    print(result["cases"], "residue witnesses", result["first_hits"])
