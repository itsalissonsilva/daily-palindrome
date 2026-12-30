"""Exact reachable-head saturation for guarded-delimiter binary addition.

Input to a table is a control and an arbitrary finite bit payload above a fixed
delimiter. The delimiter stops. Table entries are (exit control, low-first
replacement string, signed addition on the untouched payload). Head guards
use the physical bit. This implementation needs no additional suffix tests.
"""
from collections import Counter
from fractions import Fraction
from itertools import product
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
DATA = ROOT/'radius.json'
BITS = '01'


def compile_head(table, h):
    p, x, d, y = h
    z, bit = divmod(x+int(d), 2)
    r, word, amount = table[p][bit]
    tag = amount+z+y
    children = [(b, 0) for b in word]
    if children:
        children[-1] = (children[-1][0], tag)
    return (r, 0 if children else tag), children, tag


def solve(table, cap):
    # A returned control on an original letter is also an entry to the
    # next original bit, which is freely choosable over the initial domain.
    entry = {(s, 0) for s in range(len(table))}
    seen, exits, graph = set(), {}, {}
    while True:
        before = len(seen), len(exits), len(entry)
        seen.update((*p, d, 0) for p in entry for d in BITS)
        for h in sorted(seen):
            loc, children, tag = compile_head(table, h)
            if abs(tag) > cap:
                return dict(status='overflow', cap=cap, head=h, produced=tag)
            graph[h] = []
            for b, v in children:
                child = (*loc, b, v)
                graph[h].append(child)
                seen.add(child)
                if child not in exits:
                    break
                loc = exits[child]
            else:
                exits[h] = loc
                if h[1] == 0 or (h[0], h[1]) in entry:
                    if h[3] == 0:
                        entry.add(loc)
        if before == (len(seen), len(exits), len(entry)):
            break
    costs = {}
    while True:
        before = len(costs)
        for h in sorted(seen):
            if all(c in costs for c in graph[h]):
                costs[h] = 1+sum(costs[c] for c in graph[h])
        if len(costs) == before:
            break
    assert costs.keys() == exits.keys()
    assert all(compile_head(table, h)[2] in range(-cap,cap+1) for h in seen)
    status = 'terminating' if len(costs) == len(seen) else 'infinite_path'
    radius = max(max(abs(h[1]), abs(h[3]), abs(compile_head(table,h)[2])) for h in seen)
    rows = [dict(head=h, children=graph[h], exit=exits.get(h), time=costs.get(h))
            for h in sorted(seen)]
    return dict(status=status, radius=radius, entry=sorted(entry), rows=rows)


def eager(table, p, w):
    r, word, t = table[p][int(w[0])]
    m = len(w)-1
    old = int(w[:0:-1] or '0', 2)
    tail = format((old+t) % (1 << m), '0'+str(m)+'b')[::-1] if m else ''
    return r, word+tail


def direct_costs(table, proof, width):
    rows = {u['head']: u for u in proof['rows']}
    checked = 0
    for p0 in range(len(table)):
        for width0 in range(width+1):
            for bits in product(BITS, repeat=width0):
                word = ''.join(bits)
                loc, t = (p0, 0), 0
                for d in word:
                    row = rows[(*loc, d, 0)]
                    t += row['time']
                    loc = row['exit']
                p = p0
                for _ in range(t):
                    assert word
                    p, word = eager(table, p, word)
                assert not word and p == loc[0]
                checked += 1
    return checked


def by_digit(r, t):
    return tuple((r, b, t) for b in BITS)


def spectral():
    # Order: control A, control C, tag. B receives only identity.
    z, half = Fraction(0), Fraction(1, 2)
    a = ((z, half, 1), (z, z, z), (half, z, z))
    bound = (9, 2, 6)
    products = [sum(c*d for c, d in zip(row, bound)) for row in a]
    assert all(x+3*half <= y for x,y in zip(products, bound))
    return dict(names=['A','C','tag'], bound=bound, slack=[str(y-x-3*half)
                for x,y in zip(products,bound)])


def auxiliary():
    scan = []
    for i in range(13):
        n = 1 << i
        x = n*2
        t = 0
        while True:
            x -= 1
            t += 1
            if x & (x-1) == 0:
                break
        assert t == n and x == n
        scan.append(t)
    # Powers T^x on bit fields, followed by one tag, before the next letter.
    for r in range(10):
        B = 2*r+1
        for f, d, h in product(range(-B, B+1), (0, 1), range(-r, r+1)):
            assert abs((f+d)//2+h) <= B
    return scan


def presentations():
    tests = 0
    for a, m in ((3, 2), (3, 3), (3, 6), (5, 7)):
        outputs = set()
        x = m//(a-1)**2+1
        for length in range(6):
            seen = {}
            for w in product(range(m+1), repeat=length):
                value = sum(d*a**i for i, d in enumerate(w))
                u = list(w)
                while True:
                    for j in range(length-1):
                        if u[j] >= a and u[j+1] < m:
                            u[j] -= a
                            u[j+1] += 1
                            break
                    else:
                        break
                assert value == sum(d*a**i for i, d in enumerate(u))
                assert seen.setdefault(value, u) == u
                tests += 1
            assert len(seen) == 1 + m*(a**length-1)//(a-1)
            private = {a**length*x+v for v in seen}
            assert outputs.isdisjoint(private)
            outputs.update(private)
    return tests


def compute():
    nested = (((1, '01', 1),)*2, ((2, '', -1),)*2, ((0, '', 1),)*2)
    cancel = (by_digit(1, 1), by_digit(0, -1))
    pump = (by_digit(0, 1),)
    proof = solve(nested, 9)
    assert proof['status'] == 'terminating' and proof['radius'] == 4
    assert solve(nested, 4) == proof
    rejected = solve(nested, 3)
    assert rejected['status'] == 'overflow'
    assert solve(cancel, 1)['status'] == 'infinite_path'
    assert solve(cancel, 0)['status'] == 'overflow'
    assert all(solve(pump, b)['status'] == 'overflow' for b in range(10))
    example_checks = direct_costs(nested,proof,9)
    # Full grid of 21 by 21 actions. Retain every table's decision at cap 4.
    choices = [(0, ''.join(u), s) for m in range(3) for u in product(BITS, repeat=m)
               for s in (-1, 0, 1)]
    grid, counts, tests = [], Counter(), 0
    for left, right in product(choices, repeat=2):
        table = ((left,right),)
        ans = solve(table, 4)
        counts[ans['status']] += 1
        if ans['status'] == 'terminating':
            tests += direct_costs(table,ans,6)
        grid.append([left[1:], right[1:], ans['status'], ans.get('radius')])
    return dict(spectral=spectral(), nested=proof, rejected=rejected,
                cancellation=solve(cancel,1), growth=auxiliary(), example_checks=example_checks,
                grid_checks=tests, outcomes=dict(counts), grid_at_four=grid)


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    data = compute()
    text = json.dumps(data,indent=2,sort_keys=True)+'\n'
    if sys.argv[1:] == ['--save']:
        DATA.write_text(text,encoding='utf-8',newline='\n')
    elif sys.argv[1:] or text != DATA.read_text(encoding='utf-8'):
        raise ValueError("Saved radius data differs from the replay.")
    print('Radius',data['nested']['radius'],'exposed heads',len(data['nested']['rows']),
          'checks',data['example_checks'],data['grid_checks'],data['outcomes'],flush=True)
    if not sys.argv[1:]:
        print('Interval normal forms checked:', presentations(), flush=True)
        for name in ('growth/check.py','odometer/check.py','collatz/check.py','pressure.py'):
            subprocess.run([sys.executable,'-B',str(ROOT/name)],cwd=ROOT,check=True)
        print('Verified residual calculations.')


if __name__ == '__main__':
    main()
