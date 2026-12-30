"""Three synchronized carry layers, newest first. Test placement and lift."""
from functools import lru_cache
from itertools import product
from research.ancestry_strip import update,choices
from research.energy_tail import step,pairs
from research.credit_reverse import image

WORD=(6,9,9,10,12,11,4,8,11,11,16,8,9,10,11)


def modes():
    for bits in product((0,1),repeat=3):
        frames=[[(a,b,h) for a,b in product((0,1),repeat=2)
                 for h in (range(10) if g else [-1])] for g in bits]
        active=set(product(*frames))
        for q in WORD:
            active={v for s in active for v in update(q,s,False)}
            if not active:
                break
        yield bits,len(active)


@lru_cache(None)
def forward_one(q,state):
    a,b,h=state
    f,l=divmod(q+a,10)
    return tuple((l+(z if h<0 else h),(f,e,-1 if h<0 else z))
                 for e in range(2) for g,z in [divmod(q+e,10)] if b==g)


def forward(q,state):
    a,b,c=state
    for u,v in forward_one(q,c):
        for m,n in forward_one(u,b):
            for z,t in forward_one(m,a):
                yield z,(t,n,v)


def back(q,state):
    for u,v in choices(q,state[0],False):
        for m,n in choices(u,state[1],False):
            for z,t in choices(m,state[2],False):
                yield z,(v,n,t)


def lift(bits,limit=8):
    start=tuple((0,g,g or -1) for g in bits)
    pre={start:()}
    for i in range(1,limit+1):
        new={}
        for st,path in pre.items():
            for q in range(int(i==1),19):
                for z,s in forward(q,st):
                    if not i==1 or z:
                        new.setdefault(s,path+(q,))
        pre=new
        cur=pre
        for z in WORD:
            new={}
            for st,path in cur.items():
                for q,s in back(z,st):
                    new.setdefault(s,path+(q,))
            cur=new
            if not cur:
                break
        # A surviving boundary still needs a compatible center.
        for path in cur.values():
            for pad in ((),*((k,) for k in range(19)),*product(range(19),repeat=2)):
                half=path+pad
                p=half+half[::-1]
                x=image(p)
                y=step(x)
                z=step(y)
                if tuple(pairs(z)[i:i+len(WORD)])==WORD:
                    lens=list(map(lambda a:len(str(a)),(z,y,x)))+[len(p)]
                    assert tuple(a-b for a,b in zip(lens,lens[1:]))==bits
                    return i,half,z


SEEDS={
    (0,0,0):1091999238916099906900070009640700,
    (1,0,0):2959099469989999982075026006702020,
    (1,0,1):9248892765355377000000000000000005,
}


def verify():
    counts=dict(modes())
    assert set(bits for bits,k in counts.items() if k)==set(SEEDS)
    for bits,n in SEEDS.items():
        x=step(n)
        y=step(x)
        z=step(y)
        assert tuple(pairs(z)[1:16])==WORD
        lens=[len(str(i)) for i in (z,y,x,n)]
        assert tuple(a-b for a,b in zip(lens,lens[1:]))==bits
        assert lift(bits,1)[0]==1
    return counts


if __name__=="__main__":
    print(verify())
