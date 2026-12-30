"""Exact search through equal-width trades with non-growing predecessors."""
from functools import lru_cache
from research.ancestry_strip import choices
from research.energy_tail import pairs,step
from research.transfer_control import orbit,carries
from research.token_probes import lift,materialize
from research.carry_alias import signature
from pathlib import Path
import json


@lru_cache(None)
def moves(p,s,outer):
    a,b,r,h=s
    f=(p+a)//10
    out=[]
    for e in (0,1):
        if (p+e)//10!=b:
            continue
        for q in range(p%4,19,4):
            if p != q and (p in (0,9) or q in (0,9) or p%4 == 1):
                continue
            if (q>=10)!=(p>=10) or (q+a)//10!=f or (q+e)//10!=b or outer and not q:
                continue
            v=2*q+a+e-10*(f+b)
            for z,(u,t,_) in choices(q,(r,h,-1),outer):
                out.append((v,(f,e,u,t),z,q))
    return out


@lru_cache(maxsize=80000)
def links(p,stack,outer):
    if not stack:
        return [((),(),())] if p<=9 else []
    out=set()
    for v,s,z,q in moves(p,stack[0],outer):
        for rest,pred,raw in links(v,stack[1:],outer):
            out.add(((s,)+rest,(z,)+pred,(q,)+raw))
    return sorted(out)


def search(t,k,cap=10000):
    x=orbit(t)
    p=pairs(x)
    assert len(p)%2==0
    active={((0,0,0,0),)*k}
    history=[]
    peak=1
    for i,q in enumerate(p[:len(p)//2]):
        nxt={}
        for s in sorted(active):
            for w,z,u in links(q,s,i==0):
                nxt.setdefault(w,(s,z,u))
        active=nxt.keys()
        history.append(nxt)
        peak=max(peak,len(nxt))
        if not active or len(nxt)>cap:
            print(t,k,i+1,len(nxt),peak,flush=True)
            return
    for w in sorted(active):
        if all(a==b and r==h for a,b,r,h in w):
            stages=[]
            for i in range(len(history)-1,-1,-1):
                s,z,u=history[i][w]
                stages.append([(zz,uu) for ww,zz,uu in links(p[i],s,i==0) if ww==w])
                w=s
            target=tuple((x*2**i)%9 for i in range(k))
            states={(0,)*k:None}
            for options in stages[::-1]:
                nxt={}
                for zz,uu in options:
                    for r,path in states.items():
                        key=tuple((a+b)%9 for a,b in zip(r,uu))
                        if key not in nxt:
                            nxt[key]=(zz,path)
                states=nxt
            if target not in states:
                print('mod miss',len(states),flush=True)
                continue
            path=states[target]
            rows=[]
            while path is not None:
                z,path=path
                rows.append(z)
            roots=[lift(materialize(col),orbit(t+j-1)%99) for j,col in enumerate(zip(*rows[::-1]))]
            if None in roots:
                continue
            print('structural',t,k,peak,flush=True)
            for z in roots:
                y=step(z)
                assert signature(x)==signature(y)
                print('residue',x%99,y%99,flush=True)
                x=step(y)
            assert max(pairs(x))<=9
            expected=Path(__file__).with_name(f'refined_{t}.json')
            assert json.loads(expected.read_text())==dict(t=t,predecessors=list(map(str,roots)))
            return roots
    print('dead at center',t,k,peak,flush=True)


if __name__=='__main__':
    for t in (2000,2033):
        assert search(t,2)
