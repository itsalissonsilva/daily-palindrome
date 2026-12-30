"""Independent scalar check of the padded relay equations in Relay.lean.

Optional Z3. Each sum and carry is separate here. k is a prefix length
of an unbounded reflecting center. T is divisible by four and starts with G.
"""
import z3 as z


def strip(k=12, T=8, base=10, complement=False):
    if base not in (2,10) or T<=0 or T%4 or k<1:
        raise ValueError("Use a binary or decimal strip and four-step blocks")
    w=base-1
    s=z.SolverFor("QF_BV")

    def variable(name,maximum):
        # All equations stay below 32, including digit + base * carry.
        u=z.BitVec(name,6)
        s.add(z.ULE(u,maximum))
        return u

    p=[[variable(f'p{t}_{i}',2*w) for i in range(k)] for t in range(T)]
    s.add(p[0][0]<w)
    a=[variable(f'a{t}',1) for t in range(T)]
    for t in range(T):
        grow=t%2==0
        if grow:
            s.add(a[t+1]==1-a[t])
        # On the second growth, discard one transmitting column per side.
        shift=int(t%4==2)
        if shift:
            s.add(p[t][0]==w)
        low=a[t]
        prior_high=a[t]*w
        high_out=1-a[t]
        for i in range(k):
            f,r,l,h=[variable(f'{c}{t}_{i}',lim) for c,lim in zip("frlh",(1,1,w,w))]
            s.add(l+base*f==p[t][i]+low, h+base*high_out==p[t][i]+r)
            val=l+(prior_high if grow else h)
            j=i-shift
            if j<0:
                s.add(val==w)
            elif t+1<T:
                s.add(p[t+1][j]==val)
            else:
                s.add(val==(2*w-p[0][j] if complement else p[0][j]))
            low,high_out,prior_high=f,r,h
    return s,p


def audit():
    s,p=strip(12,4,2)
    for values,center in zip(p,((0,2,0),(2,1,1,2),(1,0,0,1),(2,0,2))):
        for i,v in enumerate(values):
            s.add(v==(center[i] if i<len(center) else 1))
    assert s.check()==z.sat
    print("Binary 22, known center pinned, SAT")
    for T in (4,8):
        for complement in (False,True):
            s,_=strip(12,T,10,complement)
            result=s.check()
            print("Decimal",T,"complement" if complement else "return",result,flush=True)
            assert result==z.unsat


if __name__=="__main__":
    audit()
