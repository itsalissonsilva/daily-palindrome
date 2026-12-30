"""Read-only replay for residual growth. The columns are concrete programs of length at most n."""

from itertools import product
import json
from math import comb
from pathlib import Path


def letter(mode, a, digit):
    """Output digit and whether the same state remains active."""
    if mode == "store":
        if digit == 1:
            return 4+a, False
        return digit, digit in (4, 5)
    if digit == 3:
        return 4+a, False
    if mode == "binary":
        if digit in (1, 2):
            return 3-digit, digit == 1
    elif mode == "unary":
        if digit == 1:
            return 1, True
        if digit == 2:
            return 1, False
    else:
        raise ValueError(mode)
    return digit, False


def transition(mode, program, digit):
    tail = []
    for a in program:
        digit, active = letter(mode, a, digit)
        if active:
            tail.append(a)
    return digit, tuple(tail)


def direct(mode, program, w):
    word = list(w)
    for a in program:
        for j, d in enumerate(word):
            word[j], again = letter(mode, a, d)
            if not again:
                break
    return tuple(word)


class Span:
    """Keep actual 0/1 observations as well as echelon rows modulo the test prime."""
    def __init__(self, prime):
        self.p = prime
        self.pivots = {}
        self.tests = []
        self.seen = set()

    def add(self, row):
        if row in self.seen:
            return
        self.seen.add(row)
        v = list(row)
        for j, x in enumerate(v):
            if not x:
                continue
            if j not in self.pivots:
                inv = pow(x, -1, self.p)
                self.pivots[j] = tuple((inv*a) % self.p for a in v)
                self.tests.append(row)
                return
            b = self.pivots[j]
            for k in range(j, len(v)):
                v[k] = (v[k]-x*b[k]) % self.p


def profiles(mode, n, prime):
    programs = [s for k in range(n+1) for s in product(range(2), repeat=k)]
    pos = {s: j for j, s in enumerate(programs)}
    transitions = []
    for x in range(6):
        row = []
        for w in programs:
            y, h = transition(mode, w, x)
            if mode == "binary":
                assert len(h) <= (len(w)+1)//2
            assert not x or y
            assert x or y == 0
            for tail in ((3,), (1, 2, 3), (2, 1, 4, 5)):
                assert direct(mode,w,(x,)+tail) == (y,)+direct(mode,h,tail)
            row.append((y, pos[h]))
        transitions.append(row)
    S = Span(prime)
    S.add((1,)*len(programs))
    levels = [1]
    while True:
        old = list(S.tests)
        for row in old:
            for transitions_x in transitions:
                for out in {v[0] for v in transitions_x}:
                    S.add(tuple(row[h] if y == out else 0 for y,h in transitions_x))
        if len(S.tests) == len(old):
            break
        levels.append(len(S.tests))
    # If every pair of columns is distinguished, all programs are distinct as functions.
    assert len(set(zip(*S.tests))) == len(programs)
    full = (1 << (n+1))-1
    assert len(S.tests) == {"binary": comb(n+2,2), "unary": 2*n+1, "store": full}[mode]
    D = Span(prime)
    D.add((1,)*len(programs))
    ranks = [1]
    for p in range(1, n+1):
        for f in list(D.tests):
            for g in S.tests:
                D.add(tuple(x*y for x,y in zip(f,g)))
        ranks.append(len(D.tests))
        if mode == "binary":
            assert ranks[-1] == sum(comb(k,i) for k in range(n+1) for i in range(min(k,p)+1))
    assert ranks[-1] == full
    assert (mode == "store") or ranks[-2] < full
    return dict(mode=mode, radius=n, prime=prime, programs=full, levels=levels, joint_ranks=ranks)


def odometers():
    rows = []
    for d in (1,2,3):
        for n in range(7):
            for L in (1,2,3):
                points = {tuple(0 for _ in range(d))}
                for _ in range(n):
                    points |= {tuple((x+(i==j)) % (2**L) for i,x in enumerate(y))
                               for y in points for j in range(d)}
                expected = {v for v in product(range(2**L),repeat=d) if sum(v)<=n}
                assert points == expected
                if 2**L>n:
                    assert len(points) == comb(n+d,d)
                rows.append([d,n,L,len(points)])
    return rows


def compute():
    return dict(
        profiles=[profiles(mode,n,p) for mode in ("binary","unary","store")
                  for n in (3,5) for p in (2,101)],
        odometers_d_n_L_rank=odometers()
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions.")
    data = compute()
    assert json.loads(Path(__file__).with_name("results.json").read_text(encoding="utf-8")) == data
    print("Verified 12 residual and operator profiles and 63 odometer level counts.")
