"""Seek a first energy loss while preserving two parts of a real 196 history."""
from research.transfer_control import orbit
from research.energy_tail import pairs,step
from research.sparse_renewal import need


def graft(n,left,core,start,length):
    x=list(map(int,str(n)[::-1]))
    w=len(x)
    assert left+2<=start and start+length<=core and 2*core<=w
    for i in range(left,core):
        x[i]=x[~i]=9 if start<=i<start+length else 1
    x[left]=x[left+1]=0
    # Adjust the two free slots to preserve the initial phase.
    r=n%99-(sum(x[::2])+10*sum(x[1::2]))
    diff=r*pow(10,-left,99)%99
    x[left+1],x[left]=divmod(diff,10)
    alt=int(''.join(map(str,x[::-1])))
    assert (n-alt)%99==0
    return alt


def search(t,first,last,wanted):
    import numpy as np
    n=orbit(t)
    w=len(str(n))
    horizon=(t+199)//88
    a,b=2*horizon,w//2-2*horizon
    start=w//4
    xx=[graft(n,a,b,start,l) for l in range(first,last)]
    x=np.array([list(map(int,str(y)[::-1])) for y in xx],dtype=np.int32)
    lost={}
    mins=np.full(len(x),10**9,dtype=np.int64)
    idx=np.arange(1,w+2*horizon+3)
    for i in range(2*horizon):
        p=x+x[:,::-1]
        gaps=(p*(p-9)).sum(axis=1)
        for j in np.where(gaps<=0)[0]:
            if j not in lost:
                lost[j]=i
                if i>=need(t+i):
                    print('candidate',t,w,horizon,first+int(j),i,need(t+i),int(gaps[j]),int(mins[j]),flush=True)
                    if wanted:
                        return
        mins=np.minimum(mins,gaps)
        prev=np.maximum.accumulate(np.where(p==9,0,idx[:x.shape[1]]),axis=1)
        c=np.zeros((len(x),x.shape[1]+1),dtype=np.int32)
        c[:,1:]=p>=10
        c[:,1:]=np.take_along_axis(c,prev,axis=1)
        if c[:,-1].min()!=c[:,-1].max():
            print('growth disagreement',i)
            break
        x=p+c[:,:-1]-10*c[:,1:]
        if c[0,-1]:
            x=np.pad(x,((0,0),(0,1)),constant_values=1)
    print('range',t,first,last,[(first+int(j),i) for j,i in lost.items() if i>1][:18],flush=True)


CONTROLS=((2000,33,25),(2609,38,31),(4100,58,55),(6200,104,97),(8000,128,115))


def advance_masks(p,g,a,b):
    while a and p[a-1]==9:
        a-=1
    while b*2<len(p) and p[b]==9:
        b+=1
    assert a>0 and b*2<len(p)
    return a-1+g,b+1


def replay(t,length,d):
    n=orbit(t)
    w=len(str(n))
    h=(t+199)//88
    a,b=2*h,w//2-2*h
    z=graft(n,a,b,w//4,length)
    assert pairs(n)!=pairs(z)
    assert d>=need(t+d)
    best=None
    least=[w,w]
    for i in range(d+1):
        x,y=str(n),str(z)
        v=len(x)
        assert len(y)==v and (n-z)%99==0
        assert 2*v+29<=t+i<=4*v-199
        assert n%11==0 and n%9==196*pow(2,t+i,9)%9
        assert a>0 and 2*b<v
        assert x[:a]==y[:a] and x[-a:]==y[-a:] and x[b:v-b]==y[b:v-b]
        least=[min(least[0],a),min(least[1],v-2*b)]
        p,q=pairs(n),pairs(z)
        actual=sum(u*(u-9) for u in p)
        alt=sum(u*(u-9) for u in q)
        assert actual>0 and y!=y[::-1]
        if i==d:
            assert alt<=0
            return dict(start=t,w=w,block=length,steps=d,needed=need(t+d),ends=least[0],
                        middle=least[1],terminal=v,min_prior=best,control=alt,actual=actual)
        assert alt>0
        best=alt if best is None else min(best,alt)
        n,z=step(n),step(z)
        g=len(str(n))-v
        a,b=advance_masks(p,g,a,b)


if __name__=="__main__":
    for case in CONTROLS:
        print(replay(*case),flush=True)
