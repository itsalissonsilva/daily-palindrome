"""Exact decimal exterior checks. Run python -B -m research.exterior_transfer --stop 100000."""
import argparse
import json
from research.terminal_deficits import anchored
from research.credit_reverse import cost
from research.energy_tail import pairs, step
from research.carry_balance import weights


def scan(stop):
    import numpy as np
    minima, failures, first, counts = {}, {}, {}, [0,0]
    def track(key,value,t):
        value = int(value)
        if key not in minima or minima[key][0] > value:
            minima[key] = [value,t]
        if value <= 0:
            failures[key] = failures.get(key,0)+1
            first.setdefault(key,t)

    def transition(t,p,c,x):
        if t<261:
            return
        w = len(p)
        k = 38*w//100
        u,v,y = c[:k],c[1:k+1],x[:k]
        g = int(c[-1])
        run = int(((1-u)*v).sum())
        falls = run-int(c[k])
        carried = int(v@y)
        a = int(np.maximum(p[:k]-9,0).sum())
        assert a == carried+run
        assert int(((v-u)**2).sum())==run+falls
        digit_credit = int(((y-4)*(y-5)).sum())
        exact = int(((p[:k]-4)*(p[:k]-5)).sum())
        assert exact == digit_credit+18*carried+10*(run+falls)+2*int((v-u)@y)
        hist = np.bincount(p[:k]%9,minlength=9)
        n0,n1,n2,n3 = [int(hist[0])] + [int(hist[i]+hist[9-i]) for i in range(1,4)]
        b = 18*(a+n0)+12*n1
        assert exact == b+2*n0+6*n2+2*n3
        if t<2000:
            if b<=10*w<exact:
                first.setdefault("early_rescue",[t,w,a,b,exact])
            return
        counts[g]+=1
        track(f"18A_{g}",18*a-10*w,t)
        track(f"18A_digit_floor_{g}",18*a+digit_credit-8*(run+falls)-10*w,t)
        track(f"score_{g}",b-10*w,t)
        track(f"credit_{g}",exact-10*w,t)
        if 18*a<=10*w:
            track("residual_when_needed",exact-18*a,t)
            track("omitted_when_needed",exact-b,t)
            first.setdefault("carry_shortfall",[t,w,a,b,exact])
        if t>=stop:
            return
        h = 38*len(x)//100
        low,high = x[:h],x[::-1][:h]
        d = np.abs(low-high)
        var = int(d@d)
        mass = int((2*(low*low+high*high)-9*(low+high)+80).sum())
        out = int(((low+high-4)*(low+high-5)).sum())
        assert mass == out+60*h+var
        chord = int((3*d+6*np.maximum(d-3,0)+6*np.maximum(d-6,0)).sum())
        assert var<=chord<=var+2*h
        track(f"chord_{g}",mass-60*h-chord-10*len(x),t+1)
        track(f"linear_{g}",mass-60*h-9*int(d.sum())-10*len(x),t+1)
        if not g:
            nines = int((p[:h]==9).sum())
            assert var<=h+80*nines
            track("no_growth_nines",mass-61*h-80*nines-10*len(x),t+1)

    endpoints = {}
    widths = [0]*260+[115]
    trims = np.empty(0,dtype=np.int64)
    def observe(t,q,before,m,g):
        nonlocal trims
        widths.append(len(q))
        z = before-m+g-1
        assert (m>0).all() and (z>=0).all()
        if t>stop:
            return
        trims = np.concatenate(([0],trims[:len(m)-1]))+z
        w0 = widths[t-len(m)]
        allowed = 9*w0//20+len(q)-w0-len(m)
        assert allowed-int(trims[-1])==m[-1]
        # First prefix strictly above the oldest cap. Include the empty prefix.
        k = int(np.searchsorted(np.cumsum((q-4)*(q-5),dtype=np.int64),
                                10*(w0+len(m)),side="right"))+1
        if t>=2000:
            track("columns_to_failure",int(m[-1])-k+1,t)
        if t in (1236,1288,2245,7763):
            endpoints[t] = [int(v) for v in (len(q),len(m),trims[-1],allowed,k,m[-1])]
    for t,w,gap,m,seen,caps,credit in anchored(stop+1,observe,transition=transition):
        if 2000<=t<=stop:
            track("oldest",seen[-1]-caps[-1],t)
    return dict(stop=stop,source_counts=counts,minimum=minima,failures=failures,
                first=first,windows=endpoints)


def review(task):
    """Small, dependency-free audits for the daily pipeline."""
    if task=="decimal_switch_floor":
        for q in range(19):
            for a in (0,1):
                b,y=divmod(q+a,10)
                extra=0 if a==b else 2*(y if b else 9-y)
                assert cost(q)+8*(a!=b)==18*max(0,q-9)+cost(y)+extra
        return 38,"input and carry combinations",{"uniform_bound_open":True}
    if task=="decimal_residue_rescue":
        for q in range(19):
            assert cost(q)==sum(weights(q))+(2,0,6,2,0,0,2,6,0)[q%9]
        from research.transfer_control import orbit
        p=pairs(orbit(306))
        v=p[:38*len(p)//100]
        assert (sum(sum(weights(q)) for q in v),10*len(p),sum(map(cost,v)))==(1350,1360,1440)
        return 19,"residue identities",{"rescue_step":306}
    if task=="decimal_two_step_transfer":
        from research.transfer_control import checkpoint,family
        from research.ancestry_strip import certificate
        table=checkpoint()
        assert table[-1][2:4]==((2134,12782),(-3022,-122))
        assert family(5)[-1][3][1]==-15362
        assert certificate()['control'][-2:]==[38,0]
        return 2,"matched comparisons",{"summary_induction_refuted":True,"control_rooted":False}
    if task=="decimal_adaptive_window":
        from research.terminal_deficits import scalar
        from research.transfer_control import orbit
        from research.sparse_renewal import need
        from itertools import accumulate
        from bisect import bisect_right
        start=1272
        for t,p,rows in scalar(start,orbit(start),1288):
            partial=list(accumulate(map(cost,p)))
            for m,c,b in rows:
                assert (bisect_right(partial,b)+1<=m)==(c>b)
        assert len(rows)==need(1288)==16 and m==225 and bisect_right(partial,b)+1==222
        return 16,"projected additions",{"retained":m,"minimum_required":222}
    if task=="decimal_exterior_decision":
        for a in range(10):
            for b in range(10):
                d=abs(a-b)
                chord=3*d+6*max(0,d-3)+6*max(0,d-6)
                assert d*d<=chord<=d*d+2
                assert cost(a+b)+60+d*d==2*(cost(a)+cost(b))+9*(a+b)
        for q in range(19):
            assert (q%10-(q+1)%10)**2<=1+80*(q==9)
        return 119,"digit pairs and aligned sums",{"cover_proved":False,"tail_open":True}
    raise ValueError(task)


if __name__=="__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--stop",type=int,default=8000)
    print(json.dumps(scan(parser.parse_args().stop),indent=2))
