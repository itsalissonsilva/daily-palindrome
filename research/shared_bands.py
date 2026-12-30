"""Two separated parts of the same history, with a free band between them."""
import argparse
import json
from research.terminal_deficits import anchored
from research.sparse_renewal import need
from research.energy_tail import step,pairs
from research.credit_reverse import cost


def scan(stop):
    import numpy as np
    left=right=np.empty(0,dtype=np.int32)
    records={}
    failures=[]
    early=[]
    witnesses={}
    width=[0]*260+[115]
    count=[0,0,0,0]
    credits=None
    def transition(t,p,c,x):
        nonlocal left,right,credits
        if t<260:
            return
        w=len(p)
        assert width[t]==w
        v=len(x)
        width.append(v)
        r=need(t+1)
        left=np.concatenate(([w//4],left[:r-1]))
        right=np.concatenate(([3*w//10],right[:r-1]))
        # Locate the two reset columns. Propagation through all nines
        # would invalidate this simple (non-saturating) probe.
        assert (left>0).all() and (2*right<w).all()
        while True:
            z=(p[left-1]==9)
            if not z.any():
                break
            left-=z
            assert (left>0).all()
        while True:
            z=(p[right]==9)
            if not z.any():
                break
            right+=z
            assert (2*right<w).all()
        left-=1-int(c[-1])
        right+=1
        assert (left[1:]<=left[:-1]).all() and (right[1:]>=right[:-1]).all()
        assert (left>0).all() and (2*right<=v).all()
        m,b=int(left[-1]),int(right[-1])
        q=x+x[::-1]
        outer=q[:m]
        inner=q[b:v-b]
        credits=(2*int(((outer-4)*(outer-5)).sum()),int(((inner-4)*(inner-5)).sum()))
    for t,v,gap,_,__,___,spatial in anchored(stop,transition=transition):
        m,b=int(left[-1]),int(right[-1])
        outer,inner=credits
        val=outer+inner-20*v
        assert val<=gap and inner>=0
        if t in (306,401,1236,1288,1999,2000,2196,2245,2611,7763):
            witnesses[t]=[v,need(t),m,b,outer,inner,val,gap]
        if t<2000:
            if val<=0:
                early.append(t)
            continue
        if val<=0:
            failures.append(t)
        count[(outer>20*v)+2*(inner>20*v)]+=1
        trial={"combined":val,"exterior":outer-20*v,"interior":inner-20*v,
               "band_slack_12_percent":12*v-100*(b-m),"energy":gap}
        for k,a in trial.items():
            if k not in records or a<records[k][0]:
                records[k]=[a,t,v,m,b,outer,inner,gap]
    return dict(stop=stop,minimum=records,failures=failures,early=early,
                components=count,examples=witnesses)


def verify_endpoint(t,fill=0):
    """Change every unobserved digit at the starting time. Follow both integers."""
    from research.band_escape import advance_masks
    from research.transfer_control import orbit
    d=need(t)
    n=orbit(t-d)
    w=len(str(n))
    a,b=w//4,3*w//10
    x=list(str(n))
    for i in range(a,b):
        x[i]=x[~i]=str(fill)
    trial=int(''.join(x))
    assert trial!=n
    for i in range(d+1):
        p,q=pairs(n),pairs(trial)
        v=len(q)
        assert len(p)==v and a<=b and 2*b<=v
        assert p[:a]==q[:a] and p[b:v-b]==q[b:v-b]
        if i==d:
            break
        n,trial=step(n),step(trial)
        g=len(str(trial))-v
        assert g==len(str(n))-v
        assert advance_masks(p,g,a,b)==advance_masks(q,g,a,b)
        a,b=advance_masks(q,g,a,b)
    outer=2*sum(map(cost,q[:a]))
    inner=sum(map(cost,q[b:v-b]))
    lower=outer+inner-20*v
    gap=sum(u*(u-9) for u in p)
    assert lower+2*sum(map(cost,p[a:b]))==gap
    assert lower<=sum(u*(u-9) for u in q)
    return [v,d,a,b,outer,inner,lower,gap]


def verify_window():
    """Recompute the 2000 certificate directly from integers and both resets."""
    from research.transfer_control import orbit
    from research.band_escape import advance_masks
    from pathlib import Path
    import ast
    import re
    src=Path(__file__).resolve().parents[1]/"formal"/"Continuum"/"WindowCheck.lean"
    lean=src.read_text(encoding="utf8")
    n=orbit(2000)
    assert n==int(re.search(r"def refSeed : Nat := (\d+)",lean)[1])
    cuts=ast.literal_eval(re.search(r"def cuts .* := (\[.*\])",lean)[1])
    assert len(cuts)==24 and len(str(n))==834
    a,b=208,250
    margins=[]
    for k in range(25):
        p=pairs(n)
        margins.append(2*sum(map(cost,p[:a]))+sum(map(cost,p[b:len(p)-b]))-20*len(p))
        if k==24:
            break
        y=step(n)
        g=len(str(y))-len(str(n))
        a,b=advance_masks(p,g,a,b)
        assert (a-g,b-1)==cuts[k]
        n=y
    assert min(margins)==5556 and margins.index(5556)==11
    return margins


def review(task):
    """Small checks for daily review. The uniform cover is still a premise."""
    if task=="decimal_three_layer_exclusion":
        from research.ancestry_strip import certificate
        r=certificate()
        assert r["control"][-1]==0 and r["actual"][-1]==27
        return 8,"growth histories",{"columns":15,"lift_depth":2}
    if task=="decimal_interior_examples":
        from research.strip_placement import verify
        assert [k for k in verify().values() if k]==[58,14,34]
        return 3,"full interior examples",{"offset":1}
    if task=="decimal_shared_bands":
        from research.band_escape import replay
        x=replay(2609,38,31)
        assert (x["ends"],x["middle"],x["control"])==(39,70,-1864)
        return 31,"matched transitions",{"comparison_is_rooted":False}
    if task=="decimal_inner_payment":
        for t,expected in ((1288,828),(2089,1992),(2611,7214)):
            x=verify_endpoint(t)
            assert x==verify_endpoint(t,9) and x[6]==expected
        return 6,"independent trial completions",{"minimum_surplus":828}
    if task=="decimal_shared_tail":
        trials=[verify_endpoint(t) for t in (1999,2000,2196,2245)]
        assert all(x[6]>0 for x in trials)
        return len(trials),"full-window tests",{"cover_proved":False,"tail_open":True,
                                               "certified_minimum":min(verify_window())}
    raise ValueError(task)


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--stop",type=int,default=8000)
    print(json.dumps(scan(parser.parse_args().stop)))
