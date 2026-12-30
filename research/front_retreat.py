"""Right-to-left carry proofs for retreats of the growth-code boundary."""
from functools import lru_cache
from .front_rank import W, LABELS, tau, cyclic_scan, initial, critical, extend


@lru_cache(None)
def undo(z, y):
    u,F,R = z
    l = (y%2)^R
    forw = []
    for H in (0,1):
        q = (y-l-R)//2+5*(F+H)
        prev = q-tau(u)
        if (0 <= q <= 18 and (q+l)//10 == F and (q+R)//10 == H
                and (prev,l) in LABELS):
            forw.append((prev,l,H))
    return tuple(forw)


@lru_cache(None)
def lifts(u, bits):
    """The second component 2 means the bit is free."""
    R,req = bits
    choices = []
    for a in {u,u+9,9}:
        if 0 <= a <= 18:
            b = (a+R)//10
            f = u+10*b-a
            if f in (0,1) and (a+f)//10 == f and req in (2,f):
                choices.append((a,(b,f if a==9 else 2)))
    return tuple(choices)


def start(w,j):
    h = cyclic_scan(w.raw,True)
    f = cyclic_scan(w.raw)
    return (h[(j+1)%12], f[j] if w.raw[(j+1)%12]==9 else 2)


def cut(w,j):
    return w.u[j],w.F[j],w.H[(j+1)%12]


def previous(t):
    if t:
        return W[t-1]
    # At the clock change the next wave is shifted two places left.
    from .front_rank import pair
    return pair(W[7].raw[-2:]+W[7].raw[:-2])


def cross(w,j,state,mode):
    """Two incoming GS layers. Keep raw and code agreement separate."""
    z,carry,z0,carry0,carry1 = state
    for y,r in lifts(w.u[j],carry):
        if mode == "exact" and y!=w.raw[j]:
            continue
        if mode == "first" and y==w.raw[j]:
            continue
        for l in undo(z,y):
            for a,b in lifts(z[0],carry0):
                for k in undo(z0,a):
                    for _,c in lifts(z0[0],carry1):
                        yield l,r,k,b,c


def lag_limits(t):
    """Bound r_next - d_next, allowing arbitrary history before two steps."""
    old,a,b = previous(t),W[t],W[t+1]
    assert old.nxt == a.raw
    sets = [{(cut(a,j),start(b,j),cut(old,j),start(a,j),start(old,j))}
            for j in range(12)]
    while True:
        count = sum(map(len,sets))
        for j in reversed(range(12)):
            sets[j-1].update(s for q in sets[j] for s in cross(b,j,q,"exact"))
        if sum(map(len,sets)) == count:
            break
    limits = []
    for j in range(12):
        q = sets[j]
        for depth in range(6):
            i = (j-depth)%12
            q = {s for v in q for s in cross(b,i,v,"first" if not depth else "code")}
            if not q:
                limits.append(depth)
                break
        else:
            raise ValueError("unresolved lag")
    return tuple(limits)


def add_retreats(g,t,limit):
    """Connect incoming labels to possible first different codes on the left."""
    a,b = W[t],W[t+1]
    for i in range(12):
        j = (i+1)%12
        frontier = set()
        for y,bits in lifts(b.u[j],start(b,j)):
            if y != b.raw[j]:
                for z in undo(cut(a,j),y):
                    x = t,i,z[:2]
                    assert x in g
                    frontier.add((z,bits,x))
        for distance in range(limit+1):
            k = (i-distance)%12
            more = set()
            for z,bits,x in frontier:
                for y,r in lifts(b.u[k],bits):
                    more.update((v,r,x) for v in undo(z,y))
                if distance:
                    for u,F in LABELS:
                        if u != b.u[k] and any(undo(z,y) for y,_ in lifts(u,bits)):
                            dest = ((t+1)%8,(k+2*(t==7))%12,(u,F))
                            assert dest not in g[x] or g[x][dest] == -distance
                            g[x][dest] = -distance
            frontier = more


def ranked_graph(late=0):
    g = initial()
    limits = []
    for t in range(4):
        h = max(lag_limits(t))
        limits.append(h)
        add_retreats(g,t,h-1)
    if late:
        for t in (6,7):
            add_retreats(g,t,late)
    return g,limits


def audit(late=0):
    g,limits = ranked_graph(late)
    rounds = []
    tight,p = critical(g,rounds)
    sizes = []
    for _ in range(19):
        sizes.append((len(tight),sum(map(len,tight.values()))))
        if not tight or len(tight)>6000:
            break
        tight = extend(tight,rounds)
    return limits,min(p.values()),sizes,len(rounds)


def certificate():
    from .front_rank import unique_inverse
    assert unique_inverse() == 96 and max(lag_limits(7)) == 3
    limits,minimum,sizes,rounds = audit()
    assert limits == [3,3,4,2] and minimum == -16
    assert sizes == [(426,720),(1292,2816),(1516,3012),(710,1256),
                     (798,1464),(672,1168),(126,198),(0,0)]
    assert rounds == 89
    return dict(limits=limits, minimum=minimum, sizes=sizes, rounds=rounds,
                denominator=(4-minimum)*(2*rounds+1)+1)


if __name__ == "__main__":
    print(certificate())
