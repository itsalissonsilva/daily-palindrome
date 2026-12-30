"""Positive histories with an underfunded exterior, without the exact anchor."""
from research.credit_blocks import common
from research.credit_reverse import cost, gap
from research.energy_tail import step, pairs


def fill(n, k, h):
    s = str(n)
    width = len(s)
    if k < 1 or h < 1 or width < 200*(k+2+h):
        raise ValueError("need W >= 200(k+2+h)")
    edge = 46*width//100
    a = int(s[:k]+"0"*(edge-k)+"9"*(width-2*edge)+"0"*(edge-k)+s[-k:])
    power = 10**k
    return a+(n-a)*pow(power,-1,99)%99*power


def validate(t,n,k,h):
    z = fill(n,k,h)
    assert n%99 == z%99
    assert str(z)[:k]==str(n)[:k] and str(z)[-k:]==str(n)[-k:]
    w = len(str(z))
    edge = 46*w//100
    margins = []
    for i in range(h+1):
        p = pairs(z)
        width = len(p)
        assert 2*width+29 <= t+i <= 4*width-199 and z%11==0
        assert z%9 == 196*pow(2,t+i,9)%9
        assert set(p[k+2+i:edge-i]) == {0} and set(p[edge+i:-edge-i]) == {18}
        assert gap(p)>0
        front = p[:9*width//20]
        c = sum(map(cost,front))
        assert c < 10*width
        if i:
            assert prev == front[:len(prev)] and sum(map(cost,prev))<10*(before+1)
        margins.append((gap(p),c-10*width))
        prev,before = common(front),width
        z = step(z)
    return min(v for v,_ in margins),max(u for _,u in margins)


if __name__ == "__main__":
    t,n = 0,196
    for k,h in [(1,1),(2,3),(3,8),(4,12)]:
        while len(str(n)) < 200*(k+2+h):
            n = step(n)
            t += 1
        print(t,len(str(n)),k,h,validate(t,n,k,h),flush=True)
