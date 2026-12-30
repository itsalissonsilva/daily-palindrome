"""Arithmetic of a center between two transmitting runs of mirror sum b-1.

The center uses mirror sums, not the digits of a whole seed. A center orbit
alone makes no assertion about a compatible outside or actual growth flags.
"""
from dataclasses import dataclass


def pairs(word):
    return tuple(x+y for x,y in zip(word,word[::-1]))


def canonical(c, base):
    """Identify a center with its complement and choose a low first letter."""
    if not c or c[0]==base-1:
        raise ValueError("Need a nonempty trimmed center")
    return tuple(c) if c[0]<base-1 else tuple(2*base-2-x for x in c)


@dataclass(frozen=True)
class RelayStep:
    center: tuple
    incoming: int
    removed: int


def relay(c, base, grow):
    """Execute one growth or stay between long complementary digit runs."""
    c=tuple(c)
    w=base-1
    if (base<2 or not c or c[0]==w or c!=c[::-1] or
            any(a<0 or a>2*w for a in c) or len(c)%2 and c[len(c)//2]%2):
        raise ValueError("Invalid center")
    initial=carry=int(c[0]<w)
    digits=[]
    for a in c:
        carry,d=divmod(a+carry,base)
        digits.append(d)
    assert carry==1-initial
    if grow:
        digits.append(initial*w)
    raw=pairs(digits)
    m=0
    while m*2<len(raw) and raw[m]==w:
        m+=1
    if m*2>=len(raw):
        raise ValueError("Center disappeared into the transmitting runs")
    return RelayStep(raw[m:len(raw)-m],initial,m)


def cycle(c, schedule, base=10):
    rows=[]
    for flag in schedule:
        if flag not in "GS":
            raise ValueError(flag)
        step=relay(c,base,flag=="G")
        rows.append((flag,c,step.incoming,step.removed))
        c=step.center
    return rows,c


def triple(h):
    return h-1,2*h,h-1


def double_fold(h,base):
    if not 1<=h<base:
        raise ValueError(h)
    return min(2*h,2*base-1-2*h)


def binary_family(k):
    if k<1:
        raise ValueError(k)
    return (2,)+(1,)*k+(0,2,0)+(1,)*k+(2,)


def full_step(p,base):
    ds=[]
    carry=0
    for a in p:
        carry,r=divmod(a+carry,base)
        ds.append(r)
    if carry:
        ds.append(carry)
    return pairs(ds)


def binary_entry():
    n=22
    for _ in range(11):
        s=bin(n)[2:]
        assert s!=s[::-1]
        n+=int(s[::-1],2)
    assert n==1581 and pairs(tuple(map(int,bin(n)[2:])))==binary_family(3)
    return n


def run():
    print("Binary entry after eleven steps",binary_entry())
    for b,c,s in [(2,(0,2,0),"GSGS"),(10,(2,2),"GSSSGSSSS")]:
        rows,end=cycle(c,s,b)
        assert end==c
        print("Base",b,"center only")
        for flag,core,carry,removed in rows:
            print(flag,core,"incoming",carry,"pairs absorbed",removed)
    h=7
    route=[h]
    for _ in range(3):
        h=double_fold(h,10)
        route.append(h)
    assert route==[7,5,9,1]
    print("Folded doubling mod 19",route)


if __name__=="__main__":
    run()
