"""Two full-window control families. The starting row is not the rooted 196 row."""
from research.sparse_renewal import need
from research.terminal_deficits import agreement_length


def parameters(width):
    if width < 10000 or width%10000:
        raise ValueError("use a positive multiple of 10000")
    start = 2*width+32
    delay = (start+199)//88
    assert need(start+delay)==delay and 1000*delay<=23*width
    return start,delay


def seed(width,kind):
    """Units first. Choose edge digits 0,1 and match the required phase."""
    start,d = parameters(width)
    if kind=="many_nines":
        a=3*width//10
        x=[9]*a+[0]*(width//2-a)+[9]*(width//2)
    elif kind=="low_credit":
        a=4*width//10
        c=[2,4,8,7,5,1][-d%6]
        x=[c]*a+[9]*(width-2*a)+[c]*a
    else:
        raise ValueError(kind)
    x[-1],x[0],x[1],x[2]=1,0,0,0
    target=next(n for n in range(0,99,11) if n%9==196*pow(2,start,9)%9)
    residue=(sum(x[::2])+10*sum(x[1::2]))%99
    x[2],x[1]=divmod(10*(target-residue)%99,10)
    return x


def verify(width,kind):
    import numpy as np
    start,d=parameters(width)
    x=np.array(seed(width,kind),dtype=np.int32)
    idx=np.arange(width+d+1,dtype=np.int32)
    m=width*9//20
    min_gap=10**12
    min_slack=10**12
    nines=0
    for i in range(d+1):
        w=len(x)
        assert 2*w+29<=start+i<=4*w-199
        residue=int(x[::2].sum()+10*x[1::2].sum())
        assert residue%11==0 and residue%9==196*pow(2,start+i,9)%9
        p=x+x[::-1]
        costs=(p-4)*(p-5)
        gap=int(costs.sum())-20*w
        assert gap>0
        min_gap=min(min_gap,gap)
        slack=int(5*costs[:38*w//100].sum())-52*w
        min_slack=min(min_slack,slack)
        if i==d:
            break
        last=np.maximum.accumulate(np.where(p==9,0,idx[1:w+1]))
        c=np.empty(w+1,dtype=np.int32)
        c[0]=0
        c[1:]=p>=10
        c[1:]=c[last]
        g=int(c[-1])
        nxt=agreement_length(p[:m],g)
        assert nxt>0
        nines+=m-nxt-1+g
        m=nxt
        x=p+c[:-1]-10*c[1:]
        if g:
            x=np.append(x,np.int32(1))
    assert nines==width*9//20+w-m-d-width
    if kind=="many_nines":
        assert min_slack>0 and 2*nines>d
    else:
        assert nines==0 and slack<0
    return dict(kind=kind,width=width,start=start,delay=d,nines=nines,
                min_gap=min_gap,terminal_credit_slack=slack)


if __name__=="__main__":
    for w in (10000,20000,40000):
        for family in ("many_nines","low_credit"):
            print(verify(w,family),flush=True)
