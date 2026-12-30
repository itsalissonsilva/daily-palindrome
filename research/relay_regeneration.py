"""An exact preimage criterion for arbitrary repeat returns in the two-phase map."""
from .alternating_center import Exterior, reduced_pair


def growth_code(phase, core):
    """v at each position. Its partner u is flip(v)."""
    if phase not in (0,1):
        raise ValueError(phase)
    c=phase
    f=[]
    for a in core:
        c=(a+c)//10
        f.append(c)
    return [a+b-10*k for a,b,k in zip(core,reversed(f),f)]


def flip(v):
    return 9-v if v in (-1,10) else v


def ref_code(i):
    e=Exterior(i)
    return [a+b-10*((a+f)//10) for a,f,b in (e.cell(0,j) for j in range(20))]


def regenerate(i,core,r=1):
    """Predict at least r returns without executing the stay or forming H."""
    if r<1:
        raise ValueError(r)
    if len(core)+11<40*r:
        return False
    z=growth_code(i,core)
    length=20*r-5
    if z[:length]!=(ref_code(i)*r)[:length]:
        return False
    # q[length:] followed by a low sentinel. Find the first reset.
    for j in range(length,len(z)):
        value=flip(z[j-1])+z[j]
        if value!=9:
            return value<9
    return flip(z[-1])+(1,5)[i]<10


def inverse_segment(i, first=True, alternative=False):
    """Invert one return. There is at most one ambiguous output 9 per segment."""
    b=Exterior(1-i).B[0]
    targets=b[4:] if first else b
    a,back,u=(1,0,(1,5)[i]) if first else (i,0,(5,1)[i])
    code=[]
    sums=[]
    for j,t in enumerate(targets):
        e=(t-a)%2
        f=back
        if t==9 and alternative:
            if a==back:
                raise ValueError("no mixed lift")
            f=a
        p=(t+10*(f+back)-a-e)//2
        assert (p+a)//10==f and (p+e)//10==back
        a,back=f,e
        sums.append(p)
        if first and j==0:
            assert p==(6,8)[i]
        else:
            v=p-u
            code.append(v)
            if not -1<=v<=10:
                return sums,code,None
            u=flip(v)
    return sums,code,(a,back,u)


def audit_inverse():
    for i in (0,1):
        for first in (True,False):
            p,code,state=inverse_segment(i,first)
            assert state==(i,0,(5,1)[i])
            ref=ref_code(i)
            assert code==(ref[:15] if first else ref[15:]+ref[:15])
            print(i,"initial" if first else "repeat",p,code,state)
            if not first or i==1:
                _,bad,final=inverse_segment(i,first,True)
                assert final is None
                print("mixed lift impossible at",bad[-1])


if __name__=="__main__":
    audit_inverse()
    phase,mid,count=1,[],0
    for _ in range(40):
        phase,mid,gain=reduced_pair(phase,mid)
        count+=gain
    assert (phase,len(mid),count)==(1,80,9)
    print("After 40 pairs from phase 1 and empty center",len(mid),"positions,",count,"layers")
