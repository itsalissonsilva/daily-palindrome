"""Necessary conditions from simultaneous outer columns of several additions."""
from functools import lru_cache
from itertools import product
import json
from pathlib import Path
from research.energy_tail import pairs
from research.transfer_control import orbit,permute


@lru_cache(None)
def choices(q,state,outer):
    a,b,h=state
    for_growth=h>=0
    result=[]
    for f,e in product(range(2),repeat=2):
        if for_growth:
            u=q-h+10*f-a
        else:
            u,rem=divmod(q+10*(f+b)-a-e,2)
            if rem:
                continue
        if int(outer)<=u<=18 and (u+a)//10==f and (u+e)//10==b:
            result.append((u,(f,e,(u+e)%10 if for_growth else -1)))
    return tuple(result)


def update(q,state,outer):
    if not state:
        yield ()
        return
    for u,v in choices(q,state[0],outer):
        for rest in update(u,state[1:],outer):
            yield (v,)+rest


def trace(word,depth,limit=50000):
    active={tuple((0,g,1 if g else -1) for g in bits)
            for bits in product((0,1),repeat=depth)}
    horizon=[]
    for i,q in enumerate(word):
        active={r for state in active for r in update(q,state,i==0)}
        horizon.append(len(active))
        if not active or len(active)>limit:
            break
    return horizon


def two_ancestors(target):
    """Reconstruct one positive history of two same-width steps into the folded target."""
    from research.credit_reverse import cost,phase_seed
    from research.energy_tail import step
    w=len(target)
    assert w%2==0
    initial=(0,0,-1)
    active={(initial,initial):(0,())}
    for i,q in enumerate(target[:w//2]):
        new={}
        for (a,b),(credit,half) in active.items():
            for v,s in choices(q,a,i==0):
                for u,r in choices(v,b,i==0):
                    if 2*i+2==w and (s[0]!=s[1] or r[0]!=r[1]):
                        continue
                    if (s,r) not in new or credit+cost(u)>new[s,r][0]:
                        new[s,r]=(credit+cost(u),half+(u,))
        active=new
    for _,half in active.values():
        n=phase_seed(half+half[::-1])
        if n and pairs(step(step(n)))==target:
            return n
    raise AssertionError("no witness found")


def certificate():
    from research.energy_tail import step
    from research.transfer_control import stats
    n=orbit(2609)
    order=json.loads(Path(__file__).with_name("permutation_2609.json").read_text())
    z=permute(n,order)
    p=pairs(z)
    assert p[:15]==[6,9,9,10,12,11,4,8,11,11,16,8,9,10,11]
    bad=trace(p[:15],3)
    good=trace(pairs(n)[:15],3)
    assert bad[:-1]==good[:-1] and bad[-2:]==[38,0] and good[-1]==27
    u=two_ancestors(p)
    values=[]
    for j in range(5):
        t=2607+j
        w=len(str(u))
        assert 2*w+29<=t<=4*w-199
        assert u%11==0 and u%9==196*pow(2,t,9)%9
        if j==2:
            assert pairs(u)==p and u!=z
        if j==3:
            assert u==step(z)
        values.append((t,w,u%99,*stats(u)))
        u=step(u)
    assert all(min(row[3:])>0 for row in values[:-1])
    assert values[-1][3:]==(-3022,-122)
    return dict(control=bad,actual=good,witness=values)


if __name__=="__main__":
    print(certificate())
