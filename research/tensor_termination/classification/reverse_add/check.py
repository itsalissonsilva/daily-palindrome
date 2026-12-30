"""Independent finite checks for the transport and prefix-conflict certificates."""

from itertools import combinations, product
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
BINARY = ("1", "0002121", "0012021", "0211121", "01022211", "02012021")
TERNARY = ("032234", "20033122102441132234")
CANONICAL = {
    10: (8, "HDE5E436ACH", "388205HB51BGG8H366624EHC3206640239H39D20A5FADA3H",
         (14, 11, 3, 8, 5, 16, 0, 9)),
    16: (4, (29, 13, 8, 1), (15, 19, 10, 28, 23, 1),
         (23, 3, 14, 8, 11, 25, 17, 6, 28, 0, 15)),
}


def word(s):
    return tuple(int(d, 19) if isinstance(d, str) else d for d in s)


def scan(w, c, b):
    y = []
    for a in w:
        c, d = divmod(a+c, b)
        y.append(d)
    return tuple(y), c


def strip(w, u, v, pending, b):
    low, f = scan(w, u, b)
    high, h = scan(w[::-1], v, b)
    aligned = high[::-1] if pending is None else (pending,) + high[:0:-1]
    return tuple(x+y for x,y in zip(low,aligned)), f, h, high[0]


def tile_check(tiles, joins, b, last, guard):
    assert all(not a.startswith(z) for a in tiles for z in tiles if a != z)
    for a in tiles:
        original = w = word(a)
        assert w[-1] == last
        for u,v,p in joins:
            if a == guard:
                assert max(w) >= b and any(x % 2 for x in w)
                assert any(x != b-1 for x in w)
            w, f, h, d = strip(w,u,v,p,b)
            assert (f,h) == (u,v) and (p is None or d == p)
        assert w == (last,)+original[:-1]


def binary():
    joins = [(1,0,1),(0,1,None)]*2
    tile_check(BINARY, joins, 2, 1, BINARY[1])
    stem, center = (2,1), (0,0)
    for u,v,p in joins:
        assert stem == ((1,0) if p is None else (2,1))
        z,f,h,d = strip(stem,0,v,p,2)
        assert (f,h) == (u,int(p is not None))
        assert p is None or d == p
        y,c = scan(center,u,2)
        assert c == v
        if p is not None:
            y += (p,)
        assert max(stem+center) >= 2
        center = tuple(x+y[-1-i] for i,x in enumerate(y))
        stem = z
    assert stem == (2,1) and center == (1,0,0,1)
    assert 22 + int(bin(22)[:1:-1],2) == 35
    assert folded(bits(35,2)) == (2,1,0)
    # Replay by ordinary arithmetic, including the empty concatenation.
    for count in range(4):
        for ws in product(BINARY,repeat=count):
            payload = word("".join(ws))
            p = (2,1)+payload+(0,)
            z = concrete(p)
            for _ in range(4):
                assert z != z[::-1]
                z = apply(z,2)
            assert z != z[::-1] and folded(z) == (2,1,1)+payload+(0,)


def ternary():
    joins = [(1,0,None),(1,0,None),(0,1,None),(0,0,None)]
    tile_check(TERNARY, joins, 3, 4, TERNARY[0])
    # Two equal-length messages in opposite orders, after 104 steps.
    a,b = map(word,TERNARY)
    guard = a * 140
    outputs = set()
    for msg in (a+b,b+a):
        z = concrete(guard+msg+guard)
        cut = len(guard)+len(msg)
        for _ in range(104):
            assert z != z[::-1]
            z = apply(z,3,fixed=True)
        assert folded(z)[cut:cut+26] == msg
        outputs.add(folded(z)[cut:])
    assert len(outputs)==2


def exterior(b):
    period,x,y,long = CANONICAL[b]
    stem,block = word(x),word(y)
    A,B = stem,block
    for t in range(period):
        g = 1-t%2
        assert A[0] == (2*b-3 if g else b-2)
        assert max(A)>=b and any(x!=b-1 for x in B)
        hi = scan(B[::-1],0,b)[1]
        assert hi == scan(B[::-1],1,b)[1]
        A,u,h,d = strip(A,0,hi,1 if g else None,b)
        B,f,v,p = strip(B,u,hi,d if g else None,b)
        assert h==g and u==f and hi==v and (not g or d==p)
    assert (A,B)==(stem,block)
    q,f,h,p = strip(long,0,1,0,b)
    assert (f,h,p)==(0,1,0) and q[0]!=b-1 and long[0]!=b-1
    for tile in ((b-1,),long):
        q,f,h,p = strip(tile,0,1,0,b)
        assert (f,h,p)==(0,1,0)
        z,f,h,_ = strip(q,1,0,None,b)
        assert (f,h)==(1,0) and z==(b-1,)+tile[:-1]
    # A direct finite message crossing, independent of the local strip checks.
    t = 2*len(long)
    guard = long*(3*(t//2)+2)
    for msg in (long, (b-1,)*len(long)):
        left = stem+block*(t+1)+guard+msg
        z = concrete(left+guard)
        for _ in range(t):
            assert z != z[::-1]
            z = apply(z,b)
        assert folded(z)[len(left):len(left)+len(long)] == msg


def bits(n,b):
    d = []
    while n:
        n,x = divmod(n,b)
        d.append(x)
    return tuple(d)


def apply(d,b,fixed=False):
    x = y = 0
    for i in d:
        x = x*b+i
    for i in reversed(d):
        y = y*b+i
    if not fixed:
        return bits(x+y,b)
    # Normalize to the original width by digit arithmetic.
    z = bits((x+y)%(b**len(d)),b)
    return z+(0,)*(len(d)-len(z))


def concrete(p,center=()):
    return tuple(x//2 for x in p)+center+tuple((x+1)//2 for x in p[::-1])


def folded(d):
    return tuple(d[i]+d[-1-i] for i in range(len(d)//2))


def conflicts(name,count):
    data = json.loads((HERE/name).read_text(encoding="utf-8"))
    P = list(map(tuple,data["prefixes"]))
    assert len(P)==len(set(P))==count
    assert all(0<=a<=18 for p in P for a in p)
    pairs = set(combinations(range(count),2))
    orbit = [bits(196,10)]
    for _ in range(61):
        orbit.append(apply(orbit[-1],10))
    for j,i,t,moves in data["proofs"]:
        pairs.remove((i,j))
        assert 0<=t<len(orbit) and moves
        d = orbit[t]
        for size,n in moves:
            p = folded(d)
            c = d[len(p):len(p)+len(d)%2]
            a,z = P[i],P[j]
            if p[:size] != a:
                a,z = z,a
            assert len(a)==size and p[:size]==a and n>=0
            p = z+p[size:]
            d = concrete(p,c)
            assert d and d[-1]>0 and max(d)<10 and folded(d)==p
            for _ in range(n):
                d = apply(d,10)
        assert d == d[::-1]
        if name=="positive.json":
            assert moves[-1][1]>=1
            # The folded version can forbid only carry-free input rows.
            # Test this condition independently on the final segment.
            p = orbit[t]
            free = False
            for size,n in moves:
                f = folded(p)
                z = P[j] if f[:size]==P[i] else P[i]
                p = concrete(z+f[size:],p[len(f):len(f)+len(p)%2])
                for h in range(n+1):
                    free |= all(x+y < 10 for x,y in zip(p,p[::-1]))
                    if h<n:
                        p = apply(p,10)
            assert free
    assert not pairs


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    binary()
    ternary()
    for b in CANONICAL:
        exterior(b)
    conflicts("clique.json",44)
    conflicts("positive.json",39)
    print("Verified binary and ternary transport, decimal and hexadecimal exteriors, and 946 + 741 state conflicts.")


if __name__=="__main__":
    main()
