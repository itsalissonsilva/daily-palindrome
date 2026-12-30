"""Local arithmetic for cutting a periodic half-line at the first wave seam."""
from .front_rank import W, tau, cyclic_scan
from .mixed_seam import CYCLE, requirement


def inverse(q_forward, right, y, v):
    """Possible triples of join, incoming forward stay bit and previous code."""
    return {(q, l, q-v) for q in range(19) for l in (0, 1)
            if (q+l)//10 == q_forward and (q+l)%10+(q+right)%10 == y
            and -1 <= q-v <= 10}


def at(w, i):
    return inverse(w.F[i], w.H[(i+1)%12], w.nxt[i], tau(w.u[i]))


def verify():
    a,b,c = W[:3]
    assert at(a,0) == {(17,1,7)}
    assert at(c,1) == {(10,0,0)}
    assert at(a,1) == {(1,1,-1)}
    assert at(b,1) == {(9,1,6)}
    # Incoming reverse stay bit at the preceding join is zero.
    # Run of mixed 9s or a low reset immediately before the exposed 9.
    possibilities = set()
    for p in range(10):
        u = p if p < 9 else -1
        q = 10+u
        for l in (0,1):
            y = (q+l)%10 + q%10
            if (q+l)//10 == 1 and y in (6,15):
                possibilities.add((p,q,l,y))
    assert possibilities == {(3,13,0,6),(7,17,1,15)}
    # Verify all moving cuts inside the exact tail for the 24 frames.
    from .front_rank import pair
    x = a.raw
    for j in range(24):
        i,k = j%12,(j+1)%12
        first = pair(x)
        second = pair(first.nxt)
        h,goal,bit = requirement(j)
        assert x[i] == 9 and x[i-1] != 9 and int(x[i-1]>9)==h
        assert first.q[i] == x[i-1]+(10 if not h else -10)
        assert first.H[k] == h
        assert cyclic_scan(first.nxt,True)[k] == int(CYCLE[j%8][2][0]>9)
        assert second.u[i] == goal and second.F[i] == bit
        assert second.H[k] == 1-bit
        x = second.nxt
    assert x == a.raw
    return sorted(possibilities)


if __name__ == "__main__":
    print(verify())
