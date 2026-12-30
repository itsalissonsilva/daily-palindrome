"""Finite proof for a nonretreating boundary in the mixed wave.

State stores the GS phase, position in a reference period, and (u,F)
at the last differing code, then progressively more left neighbors.
No independent prefix-search artifacts or SAT solver are used.
"""
from dataclasses import dataclass
from functools import lru_cache
from .exceptional_dynamics import codes, scan
from .reduced_prefix import tile


def tau(x):
    return {-1:10,10:-1}.get(x,x)


def cyclic_scan(row, reverse=False):
    a = row[::-1] if reverse else row
    r = tuple(scan(a+a,0)[len(a):])
    return r[::-1] if reverse else r


@dataclass(frozen=True)
class Wave:
    raw: tuple
    u: tuple
    q: tuple
    F: tuple
    H: tuple
    nxt: tuple


def pair(x):
    f,b = cyclic_scan(x), cyclic_scan(x,True)
    u = tuple(a+c-10*d for a,c,d in zip(x,f,b))
    q = tuple(u[j-1]+tau(v) for j,v in enumerate(u))
    F,H = cyclic_scan(q), cyclic_scan(q,True)
    y = tuple((a+F[j-1])%10+(a+H[(j+1)%12])%10 for j,a in enumerate(q))
    return Wave(x,u,q,F,H,y)


def reference():
    x = tile(0)
    out = []
    for t in range(9):
        if t%2==0:
            a = tile(t//2)
            assert x == tuple(a[(i-t//2)%12] for i in range(12))
        w = pair(x)
        out.append(w)
        x = w.nxt
    assert out[8].raw == out[0].raw[2:]+out[0].raw[:2]
    return tuple(out)


W = reference()


def unique_inverse():
    # The measured digits and the two carries from the right leave
    # exactly the prescribed previous code at every reference position.
    for a in W[:8]:
        for j,y in enumerate(a.nxt):
            F,R = a.F[j],a.H[(j+1)%12]
            l = (y%2)^R
            possible = []
            for H in (0,1):
                q = (y-l-R)//2+5*(F+H)
                p = q-tau(a.u[j])
                if (0 <= q <= 18 and (q+l)//10 == F and
                    (q+R)//10 == H and -1 <= p <= 10):
                    possible.append((p,l,H))
            assert possible == [(a.u[j-1],a.F[j-1],a.H[j])]
    return 96


# On a low-to-high run of nines, u=-1 and F=1. On a high-to-low
# run u=10 and F=0. The first join resets and subsequent joins copy.
LABELS = tuple((a,f) for a in range(-1,11) for f in (0,1)
               if not (a == -1 and f == 0 or a == 10 and f == 1))


@lru_cache(None)
def predecessors(label):
    u,F = label
    return tuple((a,l) for a,l in LABELS
                 if 0 <= a+tau(u) <= 18 and (a+tau(u)+l)//10 == F)


@lru_cache(None)
def possible(row):
    """Growth codes read from the innermost site toward the exterior."""
    if not row:
        return frozenset(((0,2),(1,2)))
    u = row[-1][0]
    out = set()
    for r,req in possible(row[:-1]):
        for a in (u,u+9,9):
            if not 0 <= a <= 18:
                continue
            b = (a+r)//10
            f = u+10*b-a
            if f in (0,1) and req in (2,f) and (a+f)//10==f:
                out.add((b,f if a==9 else 2))
    return frozenset(out)


def outcomes(t,i,row):
    """Rightmost mismatch at coordinate zero. Input extends to -n.
    Compute the next raw sums on 1-n through 5, then the next codes.
    """
    n = len(row)-1
    a,b = W[t:t+2]
    u = {-j:x for j,(x,_) in enumerate(row)}
    F = {-j:p for j,(_,p) in enumerate(row)}
    u.update({j:a.u[(i+j)%12] for j in range(1,6)})
    q = {}
    for j in range(1-n,6):
        q[j] = u[j-1]+tau(u[j])
        if not 0 <= q[j] <= 18:
            return
        k = (q[j]+F[j-1])//10
        if j in F and k != F[j]:
            return
        F[j] = k
    # q is exact from position 2. There are no adjacent nines in q.
    assert F[5] == a.F[(i+5)%12]
    H = a.H[(i+6)%12]
    y = {}
    for j in range(5,-n,-1):
        y[j] = (q[j]+F[j-1])%10+(q[j]+H)%10
        H = (q[j]+H)//10
    assert all(y[j] == b.raw[(i+j)%12] for j in (4,5))
    r = max(j for j in range(1,6) if y[j] != b.raw[(i+j)%12])
    high = cyclic_scan(b.raw,True)[(i+6)%12]
    R = {}
    for j in range(5,-n,-1):
        high = R[j] = (y[j]+high)//10
    for e in (0,1):
        v = {}
        lo = e
        for j in range(1-n,6):
            lo = (y[j]+lo)//10
            v[j] = y[j]+lo-10*R[j]
        if any(z < -1 or z > 10 for z in v.values()):
            raise ArithmeticError("growth code")
        last = max((j for j in v if v[j]!=b.u[(i+j)%12]),default=-n)
        assert r == 1 or last >= r
        yield last,v,e,high


def initial():
    graph = {}
    for t in range(8):
        for i in range(12):
            for z in LABELS:
                if z[0]==W[t].u[i]:
                    continue
                edges = graph[t,i,z] = {}
                for prev in predecessors(z):
                    for d,v,_,_ in outcomes(t,i,(z,prev)):
                        if d < 0:
                            continue
                        for F in (0,1):
                            g = F
                            for j in range(1,d+1):
                                g = (v[j-1]+tau(v[j])+g)//10
                            if (v[d],g) in LABELS:
                                edges[(t+1)%8,(i+d+2*(t==7))%12,(v[d],g)] = d
    return graph


def trim(graph,rounds=None):
    """Remove vertices without predecessors or successors until stable."""
    while True:
        keep = {x for x in graph if graph[x]} & {y for out in graph.values() for y in out}
        if len(keep)==len(graph):
            return graph
        if rounds is not None:
            rounds.append(1)
        graph = {x:{y:d for y,d in graph[x].items() if y in keep} for x in keep}


def critical(graph,rounds=None):
    potential = dict.fromkeys(graph,0)
    for _ in range(len(graph)):
        changed = False
        for x,out in graph.items():
            for y,d in out.items():
                new = potential[x]+2*d-1
                if new < potential[y]:
                    potential[y] = new
                    changed = True
        if not changed:
            break
    else:
        raise ArithmeticError("negative cycle")
    tight = {}
    for x,out in graph.items():
        tight[x] = {}
        for y,d in out.items():
            slack = potential[x]+2*d-1-potential[y]
            assert slack >= 0
            if not slack:
                tight[x][y] = d
    return trim(tight,rounds),potential


def extend(graph,rounds=None):
    """Intersect the tight graph with one additional physical column."""
    richer = {}
    for x,out in graph.items():
        t,i,*row = x
        for prev in predecessors(row[-1]):
            if not possible(x[2:]+(prev,)):
                continue
            edges = {}
            for last,v,e,h in outcomes(t,i,(*row,prev)):
                floor = -len(row)
                for y,d in out.items():
                    if last!=max(d,floor):
                        continue
                    if any(d-j in v and v[d-j]!=a for j,(a,_) in enumerate(y[2:])):
                        continue
                    if d < 0:
                        z = (W[t+1].u[(i+floor)%12] if d < floor
                             else y[2+d-floor][0])
                        if not (1<=z<=8 or z==9*e or z==9+e-10*h):
                            continue
                    for left in predecessors(y[-1]):
                        if d>0:
                            if left[0]!=v[d-len(row)]:
                                continue
                        elif d==0 and not (1<=left[0]<=8 or left[0]==9*e or left[0]==9+e-10*h):
                            continue
                        if possible(y[2:]+(left,)):
                            edges[y+(left,)] = d
            if edges:
                richer[x+(prev,)] = edges
    return trim(richer,rounds)


def audit():
    unique_inverse()
    g = initial()
    rounds = []
    tight,p = critical(g,rounds)
    sizes = []
    for _ in range(9):
        sizes.append((len(tight),sum(map(len,tight.values()))))
        if not tight:
            break
        tight = extend(tight,rounds)
    return len(g),min(p.values()),sizes,len(rounds)


def track(a,frames,t=0,*,records=None,width=7):
    """Measure raw and coded endpoints against the infinite continuation."""
    from .mixed_seam import cap, internal, requirement, stay
    from .mixed_seam import exposed
    n = len(a)-t
    out = []
    for j in range(t,t+frames):
        b = stay([8]+internal(a)+[exposed(a[-1])],0,requirement(j)[0])[0]
        for offset,word in enumerate((a,b)):
            s = j*2+offset
            w = W[s%8]
            base = (2*(s//8)-n)%12
            start = (base+len(word))%12
            count = max(30,width+2)
            extended = word + list((w.raw*(count//12+3))[start:start+count])
            u,v,_ = codes(extended)
            q = [8]+[x+y for x,y in zip(u,v[1:])]
            f = scan(q,0)
            r = max((i for i,x in enumerate(word) if x!=w.raw[(base+i)%12]),default=-1)
            d = max((i for i,x in enumerate(u[:len(word)+12])
                     if x!=w.u[(base+i)%12]),default=-1)
            state = (s%8,(base+d)%12,(u[d],f[d])) if d>=0 else None
            out.append((r,d,state))
            if records is not None:
                records.append((s%48,tuple(u[:width])) if d<width else None)
        a = cap(a,j)
    return out


def visit_return(a,frames,t=0,width=7):
    """Check repeated small code records, then verify the raw return directly."""
    from .mixed_seam import cap
    if width < 1:
        raise ValueError("positive record width required")
    records = []
    track(list(a),frames,t,records=records,width=width)
    seen = {}
    for j,key in enumerate(records):
        if key is None:
            continue
        if key in seen:
            lo,hi = seen[key]//2+1,j//2+1
            b = list(a)
            for k in range(lo):
                b = cap(b,t+k)
            c = b
            for k in range(lo,hi):
                c = cap(c,t+k)
            if (hi-lo)%24 or tuple(c)!=tuple(b)+tile(t+lo)*((hi-lo)//12):
                raise ArithmeticError("inconsistent code return")
            return t+lo,t+hi,tuple(b)
        seen[key] = j
    return None


if __name__ == "__main__":
    print(audit())
