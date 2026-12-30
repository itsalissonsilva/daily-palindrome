"""Independent integer check for the three-interior-state obstruction."""
from itertools import product
from research.verify_one_carry import decode,encode
from research.transfer_control import orbit
from research.energy_tail import pairs,step


def depth(word,limit=16):
    n=decode(tuple(word)+(-1,))
    for d in range(limit+1):
        if max(pairs(n))<10:
            assert str(step(n))==str(step(n))[::-1]
            return d
        n=step(n)
    return limit+1


def check():
    letters=range(19)
    first=(1,2,3)
    anchor=encode(orbit(1999))
    assert len(anchor)==418 and anchor[0]==2 and anchor[-1]==-1
    one=[depth((a,)) for a in first]
    two=[depth((a,b)) for a,b in product(first,letters)]
    three=[min(depth((a,u,v)) for a in first) for u,v in product(letters,repeat=2)]
    assert max(one+two+three)<=16
    return dict(singles=len(one),doubles=len(two),suffixes=len(three),
                maxima=[max(one),max(two),max(three)])


def all_seeds():
    # E is implicit. A single live rejecting state forces one common
    # last letter b for every productive leading letter a.
    singles=[depth((a,),23) for a in range(1,19)]
    assert max(singles)==23
    cases=[]
    for a,b in product(range(1,11),range(19)):
        first=depth((a,b),17)
        if first<=17:
            cases.append((a,b,first))
        else:
            assert a<=8
            successors=[depth((2*a+bit,b),17) for bit in (0,1)]
            assert max(successors)<=17
            cases.append((a,b,*successors))
    assert len(cases)==190
    return dict(max_single=max(singles),cases=len(cases),
                second_row=[c for c in cases if len(c)==4])


if __name__=="__main__":
    print(check())
    print(all_seeds())
