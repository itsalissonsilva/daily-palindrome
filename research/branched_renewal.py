"""Independent sets of prefix and center words. Truncate only at the exposed boundary."""
from research.energy_tail import pairs,step
from research.transfer_control import orbit
from research.credit_reverse import cost


from functools import lru_cache


@lru_cache(maxsize=32768)
def block(word,c):
    y=[]
    for x in word:
        c,t=divmod(x+c,10)
        y.append(t)
    return bytes(y),c


def add(word,c):
    chunks=[]
    for i in range(0,len(word),32):
        part,c=block(word[i:i+32],c)
        chunks.append(part)
    return b''.join(chunks),c


def combine(x,y):
    # Each byte sum is at most 18. No base-256 carry can occur.
    return (int.from_bytes(x,'little')+int.from_bytes(y,'little')).to_bytes(len(x),'little')


COSTS=bytes([cost(v) for v in range(19)]+[0]*237)


def outer(word,h):
    low,_=add(word,0)
    rev,g=add(word[::-1],h)
    high=(b'\x01'+rev[:0:-1]) if g else rev[::-1]
    return g,combine(low,high)


def middle(word,c,g):
    y,_=add(word,c)
    v=y[g:]
    return combine(v,v[::-1])


def run(cap,limit=2400):
    if cap<1:
        raise ValueError("cap must be positive")
    n=orbit(2000)
    p=pairs(n)
    left={bytes(p[:208])}
    core={bytes(p[250:-250])}
    results={}
    for t in range(2000,limit+1):
        p=pairs(n)
        w=len(p)
        a=len(next(iter(left)))
        b=(w-len(next(iter(core))))//2
        assert a<=b and bytes(p[:a]) in left and bytes(p[b:w-b]) in core
        margin=(2*min(sum(z.translate(COSTS)) for z in left)
                +min(sum(z.translate(COSTS)) for z in core)-20*w)
        if t in (2073,2089,2116) or margin<=0:
            results[t]=[margin,a,b,len(left),len(core)]
        if margin<=0:
            break
        images={outer(z,h) for z in left for h in (0,1)}
        growth={g for g,_ in images}
        if len(growth)!=1:
            results['ambiguous']=t
            break
        g=next(iter(growth))
        left={q for _,q in images}
        core={middle(z,c,g) for z in core for c in (0,1)}
        while len(left)>cap:
            left={z[:-1] for z in left}
        while len(core)>cap:
            core={z[1:-1] for z in core}
        n=step(n)
        assert len(str(n))==w+g
    return results


if __name__=="__main__":
    for k in (1,2,4,8,16,32,64,128):
        print(k,run(k),flush=True)
