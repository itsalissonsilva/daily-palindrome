"""Direct decimal controls for the support and carry estimates.

All time indices refer to the input of an addition. The orbit is continued
after a hit, including when the seed is a palindrome.
"""
from dataclasses import dataclass
from math import comb
from fractions import Fraction
import json
from collections import Counter

DELAY = 1000206827388999999095750


@dataclass(frozen=True)
class Row:
    n: int
    width: int
    occupied: tuple
    carries: tuple
    digit_sum: int
    palindrome: bool
    growth: int


def rows(n, count):
    if n <= 0:
        raise ValueError("positive seed required")
    for _ in range(count):
        s = str(n)
        a = list(map(int, reversed(s)))
        w = len(a)
        c = 0
        hits = []
        supp = []
        out = []
        for i, (x, y) in enumerate(zip(a, reversed(a))):
            if x+y:
                supp.append(i)
            c, d = divmod(x+y+c, 10)
            if c:
                hits.append(i)
            out.append(str(d))
        if c:
            out.append("1")
        value = n+int(s[::-1])
        assert str(value) == ''.join(reversed(out))
        yield Row(n, w, tuple(supp), tuple(hits), sum(a), s == s[::-1], c)
        n = value


def pack(row, r):
    """Greedy packing is optimal on the line, by leftmost exchange."""
    assert r >= 1
    picked = []
    for x in row.occupied:
        if not picked or x-picked[-1] >= r:
            picked.append(x)
    return len(picked)


def six(rows6):
    assert len(rows6) == 6
    # The central coefficient for the term without carry corrections.
    g = sum(v.growth for v in rows6[:5])
    assert 2**(5-g)*comb(g,g//2) >= 10
    # Find actual target sites reachable from a negative carry term.
    possible = set(rows6[-1].carries)
    for j, row in enumerate(rows6[:5]):
        radius = sum(v.growth for v in rows6[j+1:5])
        for i in row.carries:
            for start in (i, row.width + row.growth - 1 - i):
                possible.update(range(start, start+radius+1))
    assert all(i+g//2 in possible for i in rows6[0].occupied)
    weights = (10,8,6,4,2,1)
    budget = sum(c*len(row.carries) for c,row in zip(weights,rows6))
    assert len(rows6[0].occupied) <= budget
    return budget


def check_pair(x, y, L, d, r):
    assert 5*r <= d <= L and r >= 1
    assert y.width-x.width >= d//5
    assert pack(x,r)+pack(y,r) >= 3*pack(x,11*L)
    m = len(x.occupied)
    assert pack(y,r) >= 2*pack(x,8*m*L)


def check_fronts(x,y):
    """Independent one-step check on each component with gaps of at least 3 zeros."""
    assert y.width == x.width + x.growth
    assert y.digit_sum == 2*x.digit_sum-9*len(x.carries)
    first = last = x.occupied[0]
    for v in x.occupied[1:]+(x.width+4,):
        if v-last >= 4:
            assert any(first-1 <= u <= first for u in y.occupied)
            assert any(last+x.growth <= u <= last+1 for u in y.occupied)
            first = v
        last = v


def family(m):
    if m < 1:
        raise ValueError("positive half width required")
    n = int("6"*m+"7"*m)
    w = 2*m
    a,b,c = rows(n,3)
    assert [len(r.carries) for r in (a,b,c)] == [w,0,w-1]
    assert not a.palindrome and not b.palindrome and c.palindrome
    assert len(b.occupied) == w+1
    return n


def palindrome_restart(m):
    """A true first hit, followed by at least m additions without a hit."""
    if m < 1:
        raise ValueError("positive delay required")
    L = 2*m-1
    return int("1"*L+"4"*L+"0"*L)


def raw(n):
    s = list(map(int,str(n)))
    return tuple(x+y for x,y in zip(s,reversed(s)))


def driven(word, copies, growth):
    """Use fixed guards on either side of a repeated interior word."""
    half = (12 if growth else 2, 16, 2, 2)+tuple(word)*copies+(2,2)
    high = [min(v,9) for v in half]
    low = [v-h for v,h in zip(half,high)]
    n = int(''.join(map(str,high+low[::-1])))
    x,y = rows(n,2)
    assert x.growth == growth and not x.palindrome and not y.palindrome
    assert raw(n) == half+half[::-1]
    return Counter(raw(n)), Counter(raw(y.n))


def tile_count_check(word, image, growth):
    """Increasing the copy count changes only the two periodic interiors."""
    for k in (2,5,21):
        before = driven(word,k,growth)
        after = driven(word,k+1,growth)
        for a,b,block in zip(before,after,(word,image)):
            assert a+Counter(tuple(block)*2) == b


def local_checks():
    for a in range(19):
        if a != 9:
            tile_count_check([a],[2*(a%10+(a>=10))],False)
    tile_count_check([0,2,0],[2,2,0],True)
    tile_count_check([2,10,2],[5,0,5],False)
    tile_count_check([2,6,2],[4,8,8],True)
    tile_count_check([2,18,2],[5,16,5],False)
    tile_count_check([2,9,2],[4,18,4],False)
    tile_count_check([16,8,2],[12,17,5],False)
    reps = {0:0,1:10,2:2,4:4,5:14,7:16,8:8}
    for s in range(17):
        i,j = next((i,j) for i in reps for j in reps if i+j == s)
        tile_count_check([reps[i],reps[j]],[s,s],True)


def audit(n, steps):
    seq = list(rows(n, steps+6))
    pairs = 0
    for t in range(steps):
        x,y = seq[t:t+2]
        check_fronts(x,y)
        six(seq[t:t+6])
        if y.palindrome:
            assert not x.carries or not y.carries
        for d in (5,7,10,16,25,50):
            if t+d < len(seq):
                check_pair(x,seq[t+d],d,d,d//5)
                pairs += 1
    free = next((i for i,x in enumerate(seq[:steps]) if not x.carries),None)
    hit = next((i for i,x in enumerate(seq[1:steps+1],1) if x.palindrome),None)
    return dict(seed=str(n),steps=steps,packing_pairs=pairs,first_free=free,
                first_hit=hit,near_free=None if free is None else
                [len(x.carries) for x in seq[max(free-1,0):free+2]])


def constants():
    factor = (56+968*Fraction(2,3)**4)/1024
    assert factor < Fraction(1,4)
    return str(factor)


if __name__ == '__main__':
    local_checks()
    seeds = [(196,1024),(DELAY,320),(89,80),(29,40),(family(120),80),
             (10**511+1,160),(10**480+10**240+1,140)]
    print(json.dumps(dict(moment_factor=constants(),
                          controls=[audit(*args) for args in seeds]),indent=2))
