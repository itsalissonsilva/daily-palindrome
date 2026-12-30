"""Ordered costs, width checkpoints and exact insertion of symmetric contexts.

Mirror sums are in units-first order. An update stops at the first illegal
boundary. No unknown exterior carries are supplied in the simulation.
"""
from dataclasses import dataclass
from collections import Counter
import json
from .termination import raw, rows


def run(p, bit=0):
    digits = []
    for a in p:
        bit, d = divmod(a+bit, 10)
        digits.append(d)
    return tuple(digits), bit


def step(p):
    digits, g = run(p)
    digits += (1,)*g
    return tuple(x+y for x,y in zip(digits, reversed(digits))),g


def wrap(b, p):
    return b+p+b[::-1]


def integer(p):
    if not p or not p[0] or p != p[::-1] or any(not 0<=a<=18 for a in p):
        raise ValueError("illegal word")
    k = len(p)//2
    if len(p)%2 and p[k]%2:
        raise ValueError("odd center")
    high = [min(a,9) for a in p[:k]]
    low = [a-h for a,h in zip(p,high)]
    mid = [p[k]//2] if len(p)%2 else []
    return int(''.join(map(str,high+mid+low[::-1])))


def edges(p):
    return Counter(zip(p,p[1:]))


def probe(word, k, opposite=False):
    # Both checkpoints are genuine. Interior guards set the bits at a run of 9s.
    guard = 16 if opposite else 2
    half = (18,18,guard)+tuple(word)*k+(guard,)
    p = wrap(half,())
    a,b,c = rows(integer(p),3)
    assert a.growth == b.growth == 1 and not a.palindrome and not b.palindrome
    q,g = step(p)
    assert p == raw(a.n) and g == 1 and q == raw(b.n)
    assert q[:2] == (9,18)
    return edges(p),edges(q)


def cyclic_edges(word):
    return edges(word+word[:1])+edges(word[::-1]+word[::-1][:1])


def difference(word, image, opposite=False):
    for k in (3,7):
        x,y = probe(word,k,opposite)
        a,b = probe(word,k+1,opposite)
        assert x + cyclic_edges(word) == a
        assert y + cyclic_edges(image) == b


def alternating_image(a,b):
    def u(v,other):
        if v == 9:
            return 0 if other > 9 else 9
        return v-9*(v>9)
    return u(a,b)+u(b,a)


def verify_probes():
    # Local identities only. The proof uses formulas for arbitrary lengths.
    for a in range(19):
        for b in range(a,19):
            c = alternating_image(a,b)
            difference((a,b),(c,c))
    difference((9,),(0,),True)
    difference((0,2,0),(0,2,2))
    difference((18,16,18),(18,16,16))
    for a in range(19):
        for b in range(a,19):
            c = alternating_image(a,b)
            image = (0,9,18) if c == 9 else (uniform(c),)
            measured = marked_difference((a,b),1)
            assert any(measured == cyclic_edges((d,d)) for d in image)
        if a != 9:
            assert marked_difference((a,),2) == cyclic_edges(
                (uniform(uniform(uniform(a))),))
    for a in [2,4,8,16,14,10]:
        d = uniform(a)
        assert marked_difference((0,a,0),1) == cyclic_edges((0,d,d))
        assert marked_difference((18,18-a,18),1) == cyclic_edges((18,18-d,18-d))


def uniform(a):
    assert a != 9
    return 2*(a-9*int(a>9))


def marked_difference(word, stays):
    """One GS or GSS transition, both endpoints growth followed by stay."""
    edge = (17,16) if stays == 1 else (13,0,0,8,8,0,0)
    def counts(k):
        p = wrap(edge+(2,)*4+word*k+(2,)*4,())
        path = list(rows(integer(p),stays+3))
        assert [v.growth for v in path] == [1]+[0]*stays+[1,0]
        assert all(not v.palindrome and v.carries for v in path[:-1])
        return edges(p),edges(raw(path[stays+1].n))
    x,y = counts(7)
    a,b = counts(8)
    assert x+cyclic_edges(word) == a
    assert all(b[e]>=v for e,v in y.items())
    return b-y


def value(b):
    return sum(x*10**i for i,x in enumerate(b))


@dataclass(frozen=True)
class Cut:
    word: tuple
    growth: int
    incoming: int
    high: tuple


def exterior(b, g):
    """Return next exterior assuming the center has growth g, or None."""
    if not b or g not in (0,1):
        raise ValueError("need nonempty exterior and a bit")
    lo,c = run(b)
    hi,out = run(b[::-1],g)
    if out != g:
        return None
    if not g and c:
        return None
    if g and (b[-1],c) not in ((0,0),(9,1)):
        return None
    paired = (((1,)+hi[1:][::-1]) if g else hi[::-1])
    nxt = tuple(x+y for x,y in zip(lo,paired))
    assert value(nxt) == value(b) + value(paired) - c*10**len(b)
    return Cut(nxt,g,c,paired)


def insert_step(b,p):
    """Check exactly whether the centered row evolves as if it were alone."""
    y,g = step(p)
    cut = exterior(b,g)
    if cut is None or (cut.incoming and p[0] < 10):
        return None
    return cut,y


def observed(b,p):
    q,g = step(p)
    large,h = step(wrap(b,p))
    if g != h or large[len(b):-len(b)] != q:
        return None
    return large[:len(b)],q


def certify(b,p,period):
    """Sufficient test for indefinite synchronized insertion, with no time cutoff
    beyond the proposed period. The initiating word p is a physical full row.
    """
    if period <= 0 or not b:
        raise ValueError("need a positive period and a nonempty exterior")
    integer(p)
    integer(wrap(b,p))
    start,core = b,p
    resets = 0
    for t in range(period):
        ans = insert_step(b,p)
        if ans is None:
            return False
        cut,q = ans
        if cut.incoming and b[0] < 10:
            return False
        if max(p)<10 or all(x in (0,11) for x in p):
            return False
        resets += cut.incoming
        b,p = cut.word,q
    if b != start or p != wrap(start,core):
        return False
    assert resets
    return True


def recurrence():
    seq = list(rows(196,950))
    p = raw(seq[1].n)
    z = raw(seq[475].n)
    b = z[:102]
    assert p == (15,16,15) and z == wrap(b,p)
    assert all(v.carries and not v.palindrome for v in seq[1:476])
    assert seq[1].growth == seq[475].growth == 1
    assert sum(v.growth for v in seq[1:475]) == 204
    assert b[-1] == 15 and insert_step(b,p) is None
    assert observed(b,p) is None and not certify(b,p,474)
    assert raw(seq[2].n) == (6,13,13,6)
    assert raw(seq[476].n)[102:-102] == (12,13,13,12)
    assert seq[2].growth == 0 and seq[476].growth == 1
    assert sum(v.growth for v in seq[475:949]) == 184
    assert seq[949].width == 391
    return dict(first=1,second=475,outer_length=len(b),first_growths=204,
                second_growths=184,free_rows=0,joined_width=seq[475].width,
                predicted_width=len(z)+2*len(b),actual_width=seq[949].width,
                immediate_inner=raw(seq[476].n)[102:-102])


if __name__ == "__main__":
    verify_probes()
    print(json.dumps(recurrence(),indent=2))
