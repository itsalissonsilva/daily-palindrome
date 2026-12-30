"""All previous grafted rows are checked as folded targets, including other digit splits."""
from research.ancestry_strip import trace
from research.band_escape import CONTROLS,graft
from research.transfer_control import orbit
from research.energy_tail import pairs

EXPECTED=((3,53),(3,275),(4,97),(3,147),(4,189))


def audit(t,block,d,columns):
    n=orbit(t)
    w=len(str(n))
    h=(t+199)//88
    z=graft(n,2*h,w//2-2*h,w//4,block)
    assert 2*columns+d<=w
    bad=trace(pairs(z)[:columns],d)
    good=trace(pairs(n)[:columns],d)
    assert len(bad)==len(good)==columns and bad[-2]>0 and bad[-1]==0 and good[-1]>0
    # No exhaustion at shallower depths in this prefix.
    for k in range(1,d):
        trial=trace(pairs(z)[:columns],k)
        assert len(trial)==columns and trial[-1]>0
    # Check the actual growth pattern without merging it with other patterns.
    widths=[len(str(orbit(t-j))) for j in range(d+1)]
    mode=tuple(u-v for u,v in zip(widths,widths[1:]))
    active={tuple((0,g,1 if g else -1) for g in mode)}
    from research.ancestry_strip import update
    first=None
    for i,q in enumerate(pairs(z)[:columns]):
        active={v for state in active for v in update(q,state,i==0)}
        if not active:
            first=i+1
            break
    assert first is not None
    return dict(t=t,depth=d,columns=columns,previous=bad[-2],peak=max(bad),
                actual=good[-1],actual_growth=''.join(map(str,mode)),fixed_stop=first)


def check():
    return [audit(t,l,d,s) for (t,l,_),(d,s) in zip(CONTROLS,EXPECTED)]


if __name__=="__main__":
    for r in check():
        print(r)
