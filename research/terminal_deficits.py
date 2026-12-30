"""Nested exterior probes grouped by shared endpoint. No orbit files needed."""
import argparse
import json
from research.energy_tail import step, pairs
from research.credit_reverse import cost, gap, image
from research.credit_blocks import common
from research.sparse_renewal import need

CONTROLS = (
    (160,8863089567973934661556117677154015675834917776115660574293797660903578,312),
    (248,5022971145531413197203726469524581949725032140226338455317778220411315170491864150746173918023141245520703194,457),
)


def agreement_length(w, growth):
    """Rightmost carry reset, in one-based coordinates, or zero."""
    k = len(w)
    while k and w[k-1] == 9:
        k -= 1
    return 0 if not k else k-1+growth


def scalar(start, seed, stop):
    """Independent full projections for every lag. Always continue past failures."""
    n, live = seed, []
    for t in range(start, stop):
        p = pairs(n)
        n = step(n)
        q = pairs(n)
        assert image(p) == n
        if t < 260:
            continue
        live.insert(0,(p[:len(p)*9//20],len(p)))
        live = live[:need(t+1)]
        prev = len(q)+1
        for i,(w,width) in enumerate(live):
            v = common(w) if w else []
            m = agreement_length(w,len(q)-len(p))
            assert v == q[:m] and m <= prev
            prev = m
            live[i] = v,width
        yield t+1,q,[(len(v),sum(map(cost,v)),10*(width+d))
                     for d,(v,width) in enumerate(live,1)]


def anchored(stop, observe=None, *, transition=None):
    """Vectorized exact recurrence for all probes to the same terminal time."""
    import numpy as np
    x = np.array([6,9,1],dtype=np.int32)
    index = np.arange(stop+5,dtype=np.int32)
    m = np.empty(0,dtype=np.int32)
    caps = np.empty(0,dtype=np.int32)
    for t in range(1,stop+1):
        p = x+x[::-1]
        w = len(p)
        # last[i] = length through the final non-nine in p[:i].
        last = np.maximum.accumulate(np.where(p == 9, 0, index[1:w+1]))
        c = np.empty(w+1,dtype=np.int32)
        c[0] = 0
        c[1:] = p >= 10
        c[1:] = c[last]
        g = int(c[-1])
        x = p+c[:-1]-10*c[1:]
        if g:
            x = np.append(x,np.int32(1))
        if transition is not None:
            transition(t-1,p,c,x)
        if t < 261:
            continue
        r = need(t)
        m = np.concatenate(([9*w//20],m[:r-1]))
        caps = np.concatenate(([10*w],caps[:r-1]))+10
        before = m
        m = np.where(m==0,0,np.maximum(0,last[m-1]+g-1))
        q = x+x[::-1]
        if observe is not None:
            observe(t,q,before,m,g)
        credit = np.cumsum((q-4)*(q-5),dtype=np.int64)
        seen = np.where(m==0,0,credit[m-1])
        assert m[0]*2 <= len(q) and (m[1:]<=m[:-1]).all()
        assert (caps[1:]>=caps[:-1]).all()
        cut = 38*len(q)//100
        yield t,len(q),int(credit[-1])-20*len(q),m,seen,caps,int(credit[cut-1])


def replay(stop):
    import numpy as np
    failures, loss, quad_fail, sharp_fail, fresh_fail = set(), [], [], [], []
    check = iter(scalar(0,196,min(stop,700)))
    count = 0
    mins = {}
    clusters = []
    split_bad = []
    for t,w,g,m,s,b,spatial in anchored(stop):
        r = need(t)
        count += r
        if t <= 700:
            u,p,raw = next(check)
            assert t == u and gap(p)==g and raw == list(zip(m,s,b))
        if g <= 0:
            loss.append(t)
        # Positive slack contradicts the corresponding necessary loss inequality.
        delta = b-s
        Q = int(5*r*(r+1) - 30*r - 2*delta.sum())
        A = int(s.sum())-10*w*r
        F = int(s[0])-10*w
        # The oldest lag has the smallest retained exterior and largest cap.
        start_width = int(b[-1])//10-r
        excess = 9*start_width//20 + (w-start_width) - r - int(m[-1])
        if t >= 2000:
            trim_slack = r-2*excess
            space_slack = 5*spatial-52*w
            if trim_slack < 0 or space_slack <= 0:
                split_bad.append([t,trim_slack,space_slack])
            else:
                assert m[-1] >= 38*w//100 and 5*b[-1] <= 52*w and delta[-1] < 0
            for key,value in (("trim_slack",trim_slack),("space_slack",space_slack)):
                if key not in mins or value<mins[key][0]:
                    mins[key]=[value,t]
        if Q<=0:
            quad_fail.append(t)
        if A<=0:
            sharp_fail.append(t)
        if F<=0:
            fresh_fail.append(t)
        for key,value in (("quadratic",Q),("actual_width",A),("one_step",F)):
            if key not in mins or value<mins[key][0]:
                mins[key]=[value,t]
        if delta[-1]>=0:
            d = int(np.searchsorted(delta,0))+1
            failures.update(range(t-r,t-d+1))
            clusters.append([t,r,d,int(delta[-1]),Q,A,F,g])
        assert Q<=0 or g>0
    failed = sorted(failures)
    return dict(stop=stop, width=w, offsets=count, failed_starts=failed,
                failure_budget=all(i < need(j+1) for i,j in enumerate(failed,1)),
                bad_endpoints=clusters, minima=mins, low=loss,
                quadratic_inconclusive=quad_fail,actual_width_inconclusive=sharp_fail,
                one_step_inconclusive=fresh_fail,split_inconclusive=split_bad)


def controls():
    root = 196
    for _ in range(261):
        root = step(root)
    out = []
    for start,seed,end in CONTROLS:
        n = seed
        for _ in range(start,261):
            n = step(n)
        z = root
        diffs = []
        for t in range(261,end+1):
            a,b = pairs(z),pairs(n)
            assert len(a)==len(b) and z%99==n%99
            if t in (261,end):
                i = next(i for i in range(len(a)) if a[i]!=b[i])
                diffs.append([t,i,a[i],b[i]])
            z,n = image(a),image(b)
        for t,p,v in scalar(start,seed,end):
            if t==end:
                r = need(t)
                debt = [bill-c for _,c,bill in v]
                assert min(debt)>=0 and gap(p)<=0
                assert 2*sum(debt) >= 5*r*(r+1)-30*r
                out.append(dict(mismatches=diffs,deficits=debt,gap=gap(p)))
    return out


def audit(task):
    """Small standard-library controls for the scheduled review."""
    if task == "decimal_anchor_exact":
        checks = controls()
        assert [c["mismatches"] for c in checks] == [
            [[261,14,9,13],[312,7,9,5]],[[261,47,11,4],[457,18,12,11]]]
        return 2, "exact-anchor comparisons", {"terminal_steps":[312,457]}
    if task == "decimal_failure_reduction":
        seed = 196
        for _ in range(1950):
            seed = step(seed)
        count = 0
        for t,p,obs in scalar(1950,seed,2010):
            if t<2000:
                continue
            r,w = need(t),len(p)
            assert len(obs)==r
            m,paid,bill = obs[-1]
            a = bill//10-r
            assert 2*(9*a//20+w-(m+r+a)) <= r
            assert 5*sum(map(cost,p[:38*w//100])) > 52*w
            assert paid>bill and m>=38*w//100
            count += 1
        return count,"sampled terminal rows",{"infinite_estimates_proved":False}
    if task == "decimal_quadratic_deficit":
        samples = controls()
        for t,p,obs in scalar(0,196,406):
            pass
        debts = [b-c for _,c,b in obs]
        assert debts == [-114,-42,-42,-2,114,114]
        assert sum(c-10*len(p) for _,c,_ in obs)==22
        return len(samples)+1,"terminal deficit controls",{"step_406_signed_sum":sum(debts)}
    if task == "decimal_batch_inheritance":
        count = 0
        for t,_,obs in scalar(0,196,460):
            assert all(c>=f and b<=g for (_,c,b),(_,f,g) in zip(obs,obs[1:]))
            count += len(obs)
        return count,"nested projections",{"last_endpoint":460}
    raise ValueError(task)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--stop", type=int, default=2000)
    args = parser.parse_args()
    if args.stop < 261:
        parser.error("stop must be at least 261")
    print(json.dumps(controls()),flush=True)
    print(json.dumps(replay(args.stop)))
