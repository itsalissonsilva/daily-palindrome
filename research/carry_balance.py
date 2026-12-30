"""Run python -B -m research.carry_balance --stop 100000 from the project root."""
import argparse
import json
from research.terminal_deficits import anchored, scalar
from research.credit_reverse import cost
from research.energy_tail import pairs,step
from research.sparse_renewal import need


def weights(q):
    r = q%9
    return 18*max(0,q-9), 18*(r==0), 12*(r in (1,8))


def check(stop):
    import numpy as np
    best = {}
    bad = []
    history = np.empty(0,dtype=np.int32)
    widths = [0]*260+[115]
    events = {}
    starts = set()
    peak = [0,0]
    early = {}
    def observe(t,q,old,m,g):
        nonlocal history
        w = len(q)
        z = old-m-(1-g)
        assert (m>0).all() and (z>=0).all()
        if int(z.max())>peak[0]:
            peak[:] = [int(z.max()),t]
        history = np.concatenate(([0],history[:len(z)-1]))+z
        r = need(t)
        widths.append(w)
        start = widths[t-r]
        assert history[-1] == 9*start//20+w-start-r-int(m[-1])
        if t<2000 and t not in (1236,1288):
            return
        hist = np.bincount(q[:38*w//100],minlength=19)
        a = int(hist[10:] @ np.arange(1,10))
        n0 = int(hist[0]+hist[9]+hist[18])
        n1 = int(hist[1]+hist[8]+hist[10]+hist[17])
        score = 18*a+18*n0+12*n1
        exact = int(hist @ np.array([cost(u) for u in range(19)]))
        assert score<=exact and exact==18*a+sum(int(hist[u])*cost(u%9) for u in range(19))
        trial = dict(trim=r-2*int(history[-1]),credit=5*exact-52*w,
                     reduced=5*score-52*w,high_only=90*a-52*w)
        if t<2000:
            early[t] = dict(width=w,r=r,nines=int(history[-1]),credit=exact,**{"slack":trial})
            return
        if trial["trim"]<0 or trial["credit"]<=0 or trial["reduced"]<=0:
            bad.append(t)
        for key,value in trial.items():
            if key not in best or value<best[key][0]:
                best[key]=[value,t,w,a,n0,n1]
    for t,w,gap,m,seen,cap,credit in anchored(stop,observe):
        if seen[-1]<=cap[-1]:
            d = next(i for i,(c,b) in enumerate(zip(seen,cap),1) if c<=b)
            lo,hi = t-need(t),t-d
            starts.update(range(lo,hi+1))
            events[t] = [lo,hi]
    return dict(through=stop,early=early,minimum=best,exceptions=bad,
                peak_single_trim=peak,intervals=events,union=sorted(starts))


def short_audit():
    n=196
    for _ in range(2000):
        n=step(n)
    result=[]
    for t in range(2000,2251):
        p=pairs(n)
        block=p[:38*len(p)//100]
        score=sum(sum(weights(a)) for a in block)
        exact=sum(map(cost,block))
        assert 52*len(p)<5*score<=5*exact
        result.append((5*score-52*len(p),t))
        n=step(n)
    return min(result)


def verify_blocks():
    """Independently replay each boundary value and all intervening rows."""
    from pathlib import Path
    import re
    source = Path(__file__).resolve().parents[1]/"formal"/"Continuum"
    t,n,blocks = 0,196,0
    for _ in range(261):
        n = step(n)
        t += 1
    for band in range(8):
        code = (source/f"Prefix{band}.lean").read_text(encoding="utf-8")
        rows = re.findall(r"theorem slice(\d+) : Block (root|\(FoldInverse.row \d+\)) (\d+) \(FoldInverse.row (\d+)\)",code)
        assert len(rows)==10
        for lo,initial,count,end in rows:
            assert int(lo)==t
            assert initial==("root" if t==261 else f"(FoldInverse.row {n})")
            for _ in range(int(count)):
                p = pairs(n)
                assert sum(a*(a-9) for a in p)>0 and str(n)!=str(n)[::-1]
                n = step(n)
                t += 1
            assert n==int(end)
            blocks += 1
    assert t==2000 and blocks==80
    return blocks


def review(task):
    """Independent standard-library checks for the scheduled milestones."""
    if task=="decimal_carry_reset":
        from itertools import product
        from research.credit_blocks import common
        from research.prefix_replay import forward
        from research.terminal_deficits import agreement_length
        for p in product(range(19),repeat=3):
            for u in (0,1):
                _,(_,_,pending)=forward(p,u)
                assert len(common(p))==agreement_length(p,int(pending is not None))
        return 19**3,"three-column inputs",{"carry_choices":2}
    if task=="decimal_retention_iff":
        from research.sparse_renewal import need
        from research.terminal_deficits import agreement_length
        n=196
        widths=[0]*1237
        for t in range(1237):
            widths[t]=len(str(n))
            if t==1236:
                break
            if t==1220:
                m=9*widths[t]//20
                hits=0
            z=step(n)
            if t>=1220:
                g=len(str(z))-widths[t]
                after=agreement_length(pairs(n)[:m],g)
                hits+=m-after-1+g
                m=after
            n=z
        assert hits==12 and need(1236)==16
        assert hits==9*widths[1220]//20+widths[1236]-m-16-widths[1220]
        return 16,"steps of an early retention control",{"trailing_nines":hits}
    if task=="decimal_exterior_margin":
        for p in range(19):
            assert cost(p)==18*max(0,p-9)+cost(p%9)>=sum(weights(p))
        result=short_audit()
        assert result==(664,2245)
        return 251,"sampled exterior scores",{"minimum_scaled_margin":result[0]}
    if task=="decimal_exception_union":
        from research.sparse_renewal import scalar as forward
        union=set()
        for t,p,obs in scalar(0,196,650):
            for d,(_,paid,bill) in enumerate(obs,1):
                if paid<=bill:
                    union.add(t-d)
        # The raw endpoint scan omits lookahead at the right boundary.
        direct=forward(0,196,640)[0]
        assert sorted(j for j in union if j<640)==[j for j,_ in direct]
        return 380,"fully covered probe starts",{"failed_starts":len(direct)}
    if task=="decimal_single_credit_tail":
        return 1739,"positive energy rows",{"checked_blocks":verify_blocks(),"tail_open":True}
    raise ValueError(task)


if __name__ == "__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--stop",type=int,default=3000)
    print(json.dumps(check(parser.parse_args().stop)))
