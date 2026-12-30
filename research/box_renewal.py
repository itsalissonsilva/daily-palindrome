"""Sound interval propagation, single-seam and split certificates for 196."""
from functools import lru_cache
from research.energy_tail import pairs,step
from research.transfer_control import orbit
from research.credit_reverse import cost



@lru_cache(None)
def column(q,c):
    a,l=divmod(q[0]+c[0],10)
    b,h=divmod(q[1]+c[1],10)
    return (a,b),((l,h) if a==b else (0,9))


def advance(p):
    c=(0,0)
    y=[]
    for q in p:
        c,d=column(q,c)
        y.append(d)
    if c[0]!=c[1]:
        return None
    if c[0]:
        y.append(c)
    return [(a+c,b+d) for (a,b),(c,d) in zip(y,reversed(y))]


def slack(p):
    return sum(cost(max(l,min(4,h))) for l,h in p)-20*len(p)


def initial(n,bands):
    p=pairs(n)
    x=[(q,q) for q in p]
    for a,b in bands:
        assert 0<=a<=b<=len(p)//2
        for i in range(a,b):
            x[i]=x[~i]=(0,18)
    return x


def run(stop=2735):
    n=orbit(2000)
    p=initial(n,[(208,250)])
    best=None
    events={}
    for t in range(2000,stop+1):
        assert len(p)==len(str(n)) and all(a<=v<=b for (a,b),v in zip(p,pairs(n)))
        m=slack(p)
        if t in (2024,2048,2073,2089,2115,2116,2155):
            events[t]=[m,len(p),sum(a!=b for a,b in p)]
        if m<=0:
            events.setdefault("first_loss_of_bound",t)
        if t<=2115:
            best=min(best or (m,t),(m,t))
        p=advance(p)
        if p is None:
            events["ambiguous_growth"]=t
            break
        n=step(n)
    return best,events


def history(n,d,bands):
    p=initial(n,bands)
    hist=[p]
    for _ in range(d):
        p=advance(p)
        if p is None:
            break
        hist.append(p)
    return hist


def split_at(p,i,r):
    lo,hi=p[i]
    assert p[i]==p[~i] and lo<=r<hi
    for x in ((lo,r),(r+1,hi)):
        a=p.copy()
        a[i]=a[~i]=x
        yield a


def evaluate(p,d):
    m=slack(p)
    for _ in range(d):
        p=advance(p)
        if p is None:
            return -10**12
        m=min(m,slack(p))
    return m


def find_split():
    rows=history(orbit(2000),116,[(208,250)])
    for j in range(115,70,-1):
        p=rows[j]
        active=[i for i,(a,b) in enumerate(p[:len(p)//2]) if a<b]
        for i in active[:4]+active[-4:]:
            a,b=p[i]
            for r in sorted({a,(a+b)//2,b-1,8,9}):
                if a<=r<b:
                    m=[evaluate(x,116-j) for x in split_at(p,i,r)]
                    if min(m)>0:
                        return 2000+j,i,(a,b),r,m


if __name__=="__main__":
    import argparse
    parser=argparse.ArgumentParser()
    parser.add_argument("--split",action="store_true",help="run the slow single-threshold search")
    print(run(),flush=True)
    if parser.parse_args().split:
        print(find_split(),flush=True)
