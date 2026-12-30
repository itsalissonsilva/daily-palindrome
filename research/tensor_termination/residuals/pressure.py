"""Exact costs and growth bounds for the k-step binary high tails of T_{3,1}."""
from collections import Counter
import json
from pathlib import Path
import sys

INF = 255
DEPTH = 14
SCALE = 10**9
FILE = Path(__file__).with_name("pressure.json")


def next_level(previous):
    # Two backward sweeps around the single cycle of doubling on the units.
    n = 3*len(previous)
    current = bytearray([INF])*n
    x = 1
    cost = INF
    for _ in range(4*len(previous)):
        if x % 3 == 1:
            cost = min(cost, previous[x//3])
        x = (x + (x % 2)*n)//2
        cost = min(INF, cost+1)
        current[x] = cost
    assert x == 1
    return current


def threshold(histogram):
    # Enclose the root of sum N_j / lambda**j = 1 by rational bisection.
    maxj = max(histogram)
    def test(m):
        return sum(count*SCALE**power*m**(maxj-power)
                   for power, count in histogram.items()) - m**maxj
    a, b = SCALE, 2*SCALE
    assert test(a) > 0 > test(b)
    while b-a > 1:
        c = (a+b)//2
        if test(c) >= 0:
            a = c
        else:
            b = c
    assert test(a) >= 0 > test(b)
    return a, b


def actual(k):
    tails = set()
    for n in range(2**k):
        h = 0
        for _ in range(k):
            if n % 2:
                n = 3*n+1
                h += 1
            n //= 2
        tails.add((h,n))
    return tails


def compute():
    rows = []
    layer = bytearray([0])
    totals = [1]*(DEPTH+1)
    sets = [{(0,0)} for _ in range(DEPTH+1)]
    for h in range(1, DEPTH+1):
        layer = next_level(layer)
        counts = Counter(layer)
        assert counts.pop(INF) == 3**(h-1)
        assert min(counts) == h and max(counts) <= 4*h
        if h <= 8:
            for r, c in enumerate(layer):
                if r % 3:
                    for k in range(c, DEPTH+1):
                        sets[k].add((h,r))
        lo, hi = threshold(counts)
        rows.append(dict(odd=h, cost_counts={str(i): counts[i] for i in sorted(counts)},
                         lower_numerator=lo, upper_numerator=hi))
        for k in range(h, DEPTH+1):
            totals[k] += sum(v for j, v in counts.items() if j <= k)
    for k, total in enumerate(totals):
        result = actual(k)
        assert len(result) == total
        assert {p for p in result if p[0] <= 8} == sets[k]
    return dict(denominator=SCALE, levels=rows, direct_counts=totals)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    result = compute()
    if sys.argv[1:] == ['--save']:
        FILE.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    elif sys.argv[1:] or json.loads(FILE.read_text(encoding='utf-8')) != result:
        raise ValueError("Mismatch")
    print("Cost levels", len(result["levels"]), "direct counts", result["direct_counts"])
    print("Lower numerators", [d['lower_numerator'] for d in result["levels"]])
    print("Last cost histogram", result["levels"][-1]['cost_counts'])
