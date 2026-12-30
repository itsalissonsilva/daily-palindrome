"""Can a moving block of the anchor, with a real predecessor, force perpetual safety?"""
from itertools import product
from research.energy_tail import pairs,step
from research.transfer_control import orbit,carries
from pathlib import Path
import json


def lift(z,r):
    """Change a decimal split without changing any pair sum."""
    ds=list(map(int,str(z)[::-1]))
    states={z%99:z}
    for i in range(len(ds)//2):
        if r in states:
            return states[r]
        a,b=ds[i],ds[~i]
        inc=10**i-10**(len(ds)-1-i)
        old=list(states.values())
        for k in range(max(-a,b-9),min(9-a,b-int(i==0))+1):
            for u in old:
                m=u+k*inc
                states.setdefault(m%99,m)
    return states.get(r)


def materialize(p):
    return int(''.join(str((a+1)//2) for a in p)+''.join(str(a//2) for a in reversed(p)))


def token(x,i,k):
    p,c=pairs(x),carries(x)
    return tuple((p[j],c[j],c[-2-j]) for j in range(i,i+k))


def hunt(i,k,limit=50,max_pad=4):
    x,y=anchor
    block=tuple(pairs(x)[i:i+k])
    target=token(y,i,k)
    for total in range(1,max_pad+1):
        for left in range(0 if i==0 else 1,total+1):
            for b in product(range(19),repeat=total-1):
                last=(5-sum(block)-sum(b))%9
                for a in range(last,19,9):
                    pad=(a,)+b
                    p=pad[:left]+block+pad[left:]
                    if not 1<=p[0]<=8:
                        continue
                    z=materialize(p)
                    m=step(z)
                    if m%99!=55 or token(m,left,k)!=target:
                        continue
                    n=m
                    for j in range(limit):
                        if max(pairs(n))<=9:
                            r=lift(z,77)
                            if r is not None:
                                return [r,left,j]
                            break
                        n=step(n)
    return None


anchor=orbit(1999),orbit(2000)


def match_outer(i,k):
    x,y=anchor
    u=tuple(pairs(x)[i:i+k])
    t0,t1=token(x,i,k),token(y,i,k)
    for r in range(1,5):
        for j in range(1,r+2):
            for pad in product(range(19),repeat=r-1):
                # The leading pair pays 2 of the desired 5 modulo 9.
                for v in range((3-sum(u)-sum(pad))%9,19,9):
                    b=(2,)+pad+(v,)
                    z=materialize(b[:j]+u+b[j:])
                    n=step(z)
                    if n%10+int(str(n)[0])!=4:
                        continue
                    if token(z,j,k)!=t0 or token(n,j,k)!=t1 or carries(n)[-2]:
                        continue
                    for d in range(70):
                        if max(pairs(n))<=9:
                            m=lift(z,77)
                            if m:
                                return [m,j,d]
                            break
                        n=step(n)


def regenerate(i):
    result=hunt(i,5,40,3) or hunt(i,5,70,4)
    if result:
        z=result[0]
        if token(z,0,1)==token(anchor[0],0,1) and token(step(z),0,1)==token(anchor[1],0,1):
            return result
    return match_outer(i,5)


if __name__=='__main__':
    import sys
    controls=json.loads(Path(__file__).with_name("two_row_controls.json").read_text())
    for i in (map(int,sys.argv[1:]) if sys.argv[1:] else range(413)):
        assert regenerate(i)==controls[i],i
        print(i,controls[i],flush=True)
