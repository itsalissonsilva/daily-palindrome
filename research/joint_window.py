"""Full-window obstruction to both sufficient conditions, away from the 196 root."""
from research.window_families import parameters


def check(w):
    import numpy as np
    t,d=parameters(w)
    edge=435*w//1000
    cycle=[2,4,8,7,5,1]
    x=np.full(w,cycle[-d%6],dtype=np.int32)
    x[edge:w-edge]=9
    x[-1],x[0],x[1],x[2]=1,0,0,0
    left,guard=3,False
    a,b=w//4,3*w//10
    target=next(n for n in range(0,99,11) if n%9==196*pow(2,t,9)%9)
    now=int(x[::2].sum()+10*x[1::2].sum())
    x[2],x[1]=divmod(10*(target-now)%99,10)
    index=np.arange(w+d+1,dtype=np.int32)
    m=np.empty(0,dtype=np.int32)
    caps=np.empty(0,dtype=np.int32)
    smallest=None
    for i in range(d+1):
        v=len(x)
        residue=int(x[::2].sum()+10*x[1::2].sum())
        assert residue%9==196*pow(2,t+i,9)%9 and residue%11==0
        assert 2*v+29<=t+i<=4*v-199
        p=x+x[::-1]
        growth=v-w
        assert 2*growth<=i+3
        core=edge+growth+(i-growth)//4
        assert (p[core+1:v-core-1]==18).all()
        assert p[core]>=(18,17,15,11)[(i-growth)%4]
        digit=cycle[(i-d)%6]
        right=edge-i+growth
        assert (p[left:right]==2*digit).all()
        assert not guard or abs(int(p[left-1])-2*digit)<=1
        assert 6*left<=24+4*i+3*growth
        # Check the quarter/30% separated bands against the same model.
        assert left<=a-1<b<right and p[a-1]!=9 and p[b]!=9
        reserve=180*int((p[b:v-b]==18).sum())
        assert reserve>20*v
        costs=(p-4)*(p-5)
        gap=int(costs.sum())-20*v
        assert gap>0
        smallest=gap if smallest is None else min(smallest,gap)
        if i==d:
            break
        last=np.maximum.accumulate(np.where(p==9,0,index[1:v+1]))
        c=np.zeros(v+1,dtype=np.int32)
        c[1:]=p>=10
        c[1:]=c[last]
        g=int(c[-1])
        a+=g-1
        b+=1
        safe=guard and digit not in (4,5)
        if g:
            left+=1
            guard=safe
        elif safe:
            guard=False
        else:
            left+=1
            guard=True
        before=np.append(m,9*v//20)
        m=np.where(before==0,0,np.maximum(0,last[before-1]+g-1))
        caps=np.append(caps,10*v)+10
        x=p+c[:-1]-10*c[1:]
        if g:
            x=np.append(x,np.int32(1))
    credit=np.cumsum(costs,dtype=np.int64)
    direct=int(credit[38*v//100-1])-10*v
    paid=np.where(m==0,0,credit[m-1])-caps
    full=int(credit[45*v//100-1])
    assert full<=182*(left+45*v//100-right)<10*v
    assert direct<0 and (paid<0).all()
    assert (paid[1:]>=paid[:-1]).all()
    return dict(start=t,width=w,delay=d,terminal_width=v,minimum_gap=smallest,
                direct_surplus=direct,oldest_surplus=int(paid[0]),exterior_45=full,
                failed=int((paid<=0).sum()),center_lower=reserve)


if __name__=="__main__":
    for width in (10000,20000,40000):
        print(check(width),flush=True)
