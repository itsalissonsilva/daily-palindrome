"""Unrooted permutation control. Column numbers start at the units digit."""
from collections import defaultdict
from random import Random
from math import exp
from research.energy_tail import step,pairs
from research.credit_reverse import cost


def carries(n):
    c = [0]
    for a in pairs(n):
        c.append((a+c[-1])//10)
    return c


def orbit(t):
    n=196
    for _ in range(t):
        n=step(n)
    return n


def permute(n,order):
    digits = list(str(n)[::-1])
    out = digits.copy()
    for i,j in enumerate(order):
        out[i],out[~i] = digits[j],digits[~j]
    return int("".join(out[::-1]))


def search(t,depth=2,rounds=50000,mod=2):
    rng = Random(t)
    n = orbit(t)
    mid = step(n) if depth==2 else n
    end = step(mid)
    w = len(str(mid))
    assert len(str(n))==w and len(str(end))==w+1
    k,h = (w+1)*38//100,w*38//100
    p,q = pairs(n),pairs(mid)
    a,b = carries(n),carries(mid)
    groups = defaultdict(list)
    for i in range(12,w//2-1):
        if q[i]==9 or i in (k-1,h-1,9*w//20-1):
            continue
        key = (i%mod,i<h,i<9*w//20,q[i]>9)
        if depth==2:
            key += (a[i],a[w-1-i],a[i+1],a[w-i])
        groups[key].append(i)
    options = [l for l in groups.values() if len(l)>1]
    order = list(range(w//2))
    def value(i):
        s = (q[order[i]]+b[i])%10 + (q[order[i-1]]+b[w-i])%10
        return cost(s)
    for r in range(rounds):
        i,j = rng.sample(rng.choice(options),2)
        changed = {i,i+1,j,j+1}
        old = sum(value(z) for z in changed)
        order[i],order[j] = order[j],order[i]
        delta = sum(value(z) for z in changed)-old
        if delta>0 and rng.random()>=exp(-delta/(0.01+10*(1-r/rounds)**2)):
            order[i],order[j] = order[j],order[i]
    other = permute(n,order)
    if depth==2:
        assert step(other)==permute(mid,order)
    alt = permute(mid,order)
    assert carries(mid)==carries(alt)
    return order,stats(end),stats(step(alt))


def stats(n):
    p=pairs(n)
    w=len(p)
    return (sum(map(cost,p[:38*w//100]))-10*w,sum(a*(a-9) for a in p))


def compare(n,z,t,*,fixed_output=False):
    """Check two genuine additions from each seed, with shared summaries."""
    table=[]
    for j in range(3):
        w=len(str(n))
        a,b=str(n)[::-1],str(z)[::-1]
        assert w==len(b) and (n-z)%99==0
        assert n%11==0 and n%9==196*pow(2,t+j,9)%9
        assert 2*w+29<=t+j<=4*w-199
        k=38*w//100
        assert sum(pairs(n))==sum(pairs(z))
        for h in (k,45*w//100,w//2):
            if j<2 or fixed_output:
                assert sorted(a[:h])==sorted(b[:h])
                assert sorted(a[::-1][:h])==sorted(b[::-1][:h])
            if j<2:
                assert sorted(pairs(n)[:h])==sorted(pairs(z)[:h])
        def v(s):
            return sum((int(s[i])-int(s[~i]))**2 for i in range(k))
        table.append((w,n%99,stats(n),stats(z),v(a),v(b)))
        if j<2:
            assert carries(n)==carries(z)
            assert stats(n)==stats(z) and min(stats(n))>0
            n,z=step(n),step(z)
        else:
            assert min(stats(n))>0 and max(stats(z))<0
            def mass(s):
                return sum(2*cost(int(d))+9*int(d) for d in s[:k]+s[-k:])
            assert stats(n)[0]-stats(z)[0]==v(b)-v(a)+mass(a)-mass(b)
            if fixed_output:
                assert mass(a)==mass(b)
    return table


def checkpoint():
    """Freeze the result of search(2609,2,25000,1) then swap slots 14,65 for phase."""
    from pathlib import Path
    import json
    from research.energy_tail import inverse_stops
    order=json.loads(Path(__file__).with_name("permutation_2609.json").read_text())
    n=orbit(2609)
    assert sorted(order)==list(range(549))
    z=permute(n,order)
    assert step(z)==permute(step(n),order)
    assert inverse_stops(z)=={0:0,1:12}
    assert inverse_stops(n)=={0:0,1:None}
    for u,v in [(n,z),(step(n),step(z)),(step(step(n)),step(step(z)))]:
        assert str(u)[:12]==str(v)[:12] and str(u)[-12:]==str(v)[-12:]
    return compare(n,z,2609)


def family(m):
    """Width 400m. Same margins, phases and carry words until the shift."""
    if m<5:
        raise ValueError("m must be at least five")
    w=400*m
    t=2*w+32
    def seed(alternate):
        x=[0]*w
        x[0],x[-1]=5,1
        x[3]=x[~3]=7
        for i,j in ((4,152*m),(152*m,180*m),(180*m,200*m)):
            r=(j-i)//4
            assert j-i==4*r
            block=([14,17]*r+[17,14]*r if alternate else [14]*r+[17]*(2*r)+[14]*r)
            for a,q in enumerate(block,i):
                x[a],x[~a]=(7,7) if q==14 else (8,9)
        target=next(v for v in range(0,99,11) if v%9==196*pow(2,t,9)%9)
        residue=sum(x[::2])+10*sum(x[1::2])
        x[2],x[1]=divmod(10*(target-residue)%99,10)
        return int("".join(map(str,x[::-1])))
    return compare(seed(False),seed(True),t,fixed_output=True)


if __name__=="__main__":
    print(checkpoint())
    for m in (5,6,10):
        print(m,family(m))
