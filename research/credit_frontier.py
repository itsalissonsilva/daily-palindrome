"""Price the possible columns in a shared backward history, pruning over-budget prefixes."""
from research.ancestry_strip import choices
from research.box_renewal import history,slack
from research.transfer_control import orbit
from research.credit_reverse import cost


def allowed(q,stack,limits):
    if not stack:
        yield ()
        return
    lo,hi=limits[0]
    for v,s in choices(q,stack[0],False):
        if lo<=v<=hi:
            for t in allowed(v,stack[1:],limits[1:]):
                yield (s,)+t


def price(rows,k,cap=15000):
    w=len(rows[-1])
    modes=[len(rows[-i])-len(rows[-1-i]) for i in range(1,k+1)]
    active={tuple((0,g,1 if g else -1) for g in modes):0}
    target=-slack(rows[-1])//2
    peak=1
    # Stop before every possible center. Independent minimum on the rest.
    for i in range(len(rows[-1-k])//2):
        lo,hi=rows[-1][i]
        base=cost(max(lo,min(4,hi)))
        limits=[p[i] for p in reversed(rows[-1-k:-1])]
        new={}
        for q in range(lo,hi+1):
            inc=cost(q)-base
            if inc>target:
                continue
            for s,old in active.items():
                if old+inc>target:
                    continue
                for z in allowed(q,s,limits):
                    new[z]=min(new.get(z,target+1),old+inc)
        active=new
        peak=max(peak,len(new))
        if not active or len(new)>cap:
            return ('empty' if not active else 'cap',i+1,peak)
    return 'survive',min(active.values()),peak


if __name__=="__main__":
    rows=history(orbit(2000),116,[(208,250)])
    for k in range(1,14):
        x=price(rows,k)
        print(k,x,flush=True)
        if x[0]!='survive':
            break
