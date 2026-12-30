"""Unrestricted phase-zero 24-frame return with shared endpoint variables.

Run from the root with python -B -m research.return_csp --help.
"""
from collections import deque
from functools import cache
from itertools import product
from pathlib import Path
from time import perf_counter
import argparse
import bisect
import json
import hashlib
import sys

from .mixed_seam import CYCLE, cap, finite_prefix, requirement
from .return_graph import trim, step, cyclic, trace, decode, START
from .global_cut import CNF, ROOT
from .seam_linear import TILE

CACHE = ROOT / "research/agent_results/mixed-seam-prefix/2026-12-17_0651_agent/checkpoints"
CYCLE3 = ((17,13,14),(17,5,0),(17,6,11),(17,8,17))
BITS = (0,1)
SUM = tuple(range(19))
CODE = tuple(range(-1,11))


def collect_left(path, depth=7):
    """Project a longer physical prefix to a graph, preserving edge labels."""
    buf = path.read_bytes()
    if sys.byteorder != "little" or len(buf) != 2410282*8:
        raise ValueError("Expected a complete little-endian LeftCore[11] file")
    a = memoryview(buf).cast("Q")
    if not 5 <= depth <= 8:
        raise ValueError(depth)
    keep = set()
    mul = 19**(11-depth)
    i = 0
    while i < len(a):
        value = a[i]//mul
        keep.add(value)
        i = bisect.bisect_left(a, (value+1)*mul, i+1)
    edges = {(17,17): START}
    for w in range(2,depth+1):
        words = {x//19**(depth-w) for x in keep}
        e = step(edges)
        edges = cyclic(trim({(x,y):s for (x,y),s in e.items() if x in words and y in words}))
    def project(k):
        scale = 19**(depth-k)
        return {(x//scale,y//scale) for x,y in edges}
    left = []
    for x,y in sorted(project(5)):
        a1, a2 = decode(x,5), decode(y,5)
        i = CYCLE3.index(tuple(a1[:3]))
        assert tuple(a2[:3]) == CYCLE3[(i+1)%4]
        left.append([i, *a1[3:], *a2[3:]])
    meta = dict(depth=depth, checksum=hashlib.sha256(buf).hexdigest(),
                vertices=len({x for x,y in edges}), edges=len(edges),
                pairs5=len(left), pairs4=len(project(4)), walks4=trace(project(4)))
    return left, meta


def prepare(directory=CACHE, depth=7):
    left, info = collect_left(directory/"leftcore11.bin", depth)
    raw = (directory/"exact_boundary_theorems.json").read_bytes()
    info["boundary_sha256"] = hashlib.sha256(raw).hexdigest()
    rp = json.loads(raw)["rightProj"]
    right = [rp[str(i)]["len4"] for i in range(8)]
    return dict(left=left, right=right, info=info)


class Relation:
    """Supports of all values as integer bitsets of row indices."""
    def __init__(self, entries):
        self.rows = tuple(entries)
        self.full = (1 << len(self.rows))-1
        self.index = []
        for col in zip(*self.rows):
            d = {}
            for i, x in enumerate(col):
                d[x] = d.get(x, 0) | (1 << i)
            self.index.append(d)

    @cache
    def restrict(self, i, domain):
        v = 0
        for x in domain:
            v |= self.index[i].get(x,0)
        return v

    def narrow(self, values):
        mask = self.full
        for i, dom in enumerate(values):
            mask &= self.restrict(i,dom)
        return mask


def tau(u):
    return 9-u if u in (-1,10) else u


GROW = Relation((x,l,r,(x+l)//10,(x+r)//10,x+(x+l)//10-10*((x+r)//10))
                for x,l,r in product(SUM,BITS,BITS))
JOIN = Relation((a,b,a+tau(b)) for a,b in product(CODE,CODE) if a+tau(b) in SUM)
STAY = Relation((x,l,r,(x+l)//10,(x+r)//10,(x+l)%10+(x+r)%10)
                for x,l,r in product(SUM,BITS,BITS))
EXPOSE = Relation((v,(v+10)%20) for v in SUM if v!=9)
PHASE = [Relation([(i,j,CYCLE3[(i+k)%4][j]) for i in range(4) for j in (1,2)])
         for k in range(4)]


class Network:
    def __init__(self):
        self.dom = []
        self.links = []
        self.cons = []

    def new(self, vals=SUM):
        i = len(self.dom)
        self.dom.append(tuple(vals))
        self.links.append([])
        return i

    def fix(self, x, value):
        self.dom[x] = (value,) if value in self.dom[x] else ()

    def add(self, table, *xs):
        assert len(xs)==len(table.index)
        for x in xs:
            self.links[x].append(len(self.cons))
        self.cons.append((table,xs))

    def propagate(self):
        pending = deque(range(len(self.cons)))
        queued = [True]*len(pending)
        while pending:
            i = pending.popleft()
            queued[i] = False
            tab, xs = self.cons[i]
            mask = tab.narrow(self.dom[x] for x in xs)
            if not mask:
                return False
            for j,x in enumerate(xs):
                if len(self.dom[x])==1:
                    continue
                d = tab.index[j]
                keep = tuple(a for a in self.dom[x] if d.get(a,0) & mask)
                if keep != self.dom[x]:
                    self.dom[x] = keep
                    for k in self.links[x]:
                        if k != i and not queued[k]:
                            pending.append(k)
                            queued[k]=True
        return True

    def encode(self):
        # Each allowed tuple has a selector. Every chosen value needs support.
        c = CNF()
        lits = []
        for d in self.dom:
            if len(d) == 1:
                lits.append({})
            elif len(d) == 2:
                v = c.var()
                lits.append({d[0]:v,d[1]:-v})
            else:
                lits.append(dict(zip(d,c.choice(len(d)))))
        for tab, xs in self.cons:
            free = [(j,x) for j,x in enumerate(xs) if lits[x]]
            if len(free)<2:
                continue
            mask = tab.narrow(self.dom[x] for x in xs)
            if len(free)==2:
                for j,x in free:
                    k,y = next(v for v in free if v!=(j,x))
                    for a,l in lits[x].items():
                        vals = [r for b,r in lits[y].items()
                                if tab.index[j][a] & tab.index[k][b] & mask]
                        if len(vals)<len(lits[y]):
                            c.add(-l,*vals)
                continue
            supports = {l:[] for j,x in free for l in lits[x].values()}
            while mask:
                low = mask & -mask
                mask -= low
                row = tab.rows[low.bit_length()-1]
                z = c.var()
                for j,x in free:
                    l = lits[x][row[j]]
                    c.add(-z,l)
                    supports[l].append(z)
            for l, vals in supports.items():
                c.add(-l,*vals)
        return c,lits


def make(n, data, fixed=None, returned=True, phase=None, suffix=None, frame_count=24):
    if n < 11 or (returned and frame_count != 24):
        raise ValueError("Need at least 11 columns and 24 frames for a return")
    net = Network()
    new, add = net.new, net.add
    const = [new([i]) for i in SUM]
    def row(width):
        return [const[17]]+[new() for _ in range(width-1)]
    a = row(n)
    if fixed is not None:
        assert len(fixed)==n
        for x, v in zip(a,fixed):
            net.fix(x,v)
    if suffix is not None:
        for x, v in zip(a[-3:],suffix,strict=True):
            net.fix(x,v)
    fac = new(range(4))
    if phase is not None:
        net.fix(fac, phase)
    left = [Relation([(i,*r[1:]) for r in data["left"] for i in [(r[0]-k)%4]])
            for k in range(4)] if data else None
    right = [Relation(r) for r in data["right"]] if data else None
    x = a
    rows = [a]
    for t in range(2*frame_count):
        h, target, bit = requirement(t//2)
        ph = (t//2)%8
        even = t%2 == 0
        if even:
            if data:
                add(right[ph],*x[-4:])
            net.dom[x[-1]] = tuple(v for v in net.dom[x[-1]] if v != 9 and (v>9)==bool(h))
        y = a+[const[v] for v in TILE*2] if returned and t==47 else row(len(x)+int(even))
        if data:
            for j in (1,2):
                add(PHASE[t%4],fac,const[j],x[j])
            add(left[t%4],fac,x[3],x[4],y[3],y[4])
        b = [new(BITS) for _ in x]+[const[0 if even else int(CYCLE[ph][2][0]>9)]]
        f = const[0]
        u = []
        for j,p in enumerate(x):
            nxt, code = new(BITS),new(CODE)
            add(GROW,p,f,b[j+1],nxt,b[j],code)
            u.append(code)
            f = nxt
        q = [const[8]]
        for j in range(1,len(x)):
            q.append(new())
            add(JOIN,u[j-1],u[j],q[-1])
        if even:
            q.append(new())
            add(EXPOSE,x[-1],q[-1])
        else:
            net.fix(u[-1],target)
        H = [new(BITS) for _ in q]+[const[h if even else 1-bit]]
        F = const[0]
        for j,v in enumerate(q):
            nxt = new(BITS)
            add(STAY,v,F,H[j+1],nxt,H[j],y[j])
            F = nxt
        if not even:
            net.fix(F,bit)
        rows.append(y)
        x = y
    return net,rows,fac


def verify(a):
    from .check_seam_witness import verify as check
    x = list(a)
    for t in range(24):
        x = cap(x,t)
    if x != a + TILE*2:
        raise ValueError("return mismatch")
    check({"prefix":a,"frames":24,"b":1})


def attempt(n, data, timeout, phase=None, suffix=None):
    start = perf_counter()
    net, rows, fac = make(n,data,phase=phase,suffix=suffix)
    rec = dict(n=n,shift=phase,suffix=suffix,status="open")
    if not net.propagate():
        rec["status"]="inconsistent"
    else:
        rec["start_domains"] = [len(net.dom[x]) for x in rows[0]]
        rec["undetermined_sums"] = sum(len(net.dom[x])>1 for row in rows[:-1] for x in row)
        rec["total_sums"] = sum(map(len,rows[:-1]))
        if timeout:
            c,lits = net.encode()
            rec.update(variables=c.n,clauses=len(c.buf),build=round(perf_counter()-start,3))
            rec["status"],values = c.solve(timeout)
            if values is not None:
                def chosen(x):
                    if not lits[x]:
                        return net.dom[x][0]
                    return next(a for a,l in lits[x].items() if (abs(l) in values)==(l>0))
                a = [chosen(x) for x in rows[0]]
                verify(a)
                rec["candidate"] = {"prefix":a,"frames":24,"b":1}
    rec["seconds"] = round(perf_counter()-start,3)
    return rec


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--prepare",action="store_true")
    ap.add_argument("--depth",type=int,default=7)
    ap.add_argument("--data",type=Path,default=Path(__file__).with_name("return_domains.json"))
    ap.add_argument("--lengths",nargs="+",type=int,default=range(26,34))
    ap.add_argument("--phase",type=int,choices=range(4))
    ap.add_argument("--suffix",type=int,nargs=3)
    ap.add_argument("--timeout",type=int,default=0,help="Z3 seconds per length, zero for propagation only")
    ap.add_argument("--log",type=Path)
    ns=ap.parse_args()
    if ns.prepare:
        data=prepare(depth=ns.depth)
        ns.data.write_text(json.dumps(data),encoding="utf8")
        print(data["info"],flush=True)
    else:
        data=json.loads(ns.data.read_text(encoding="utf8"))
    for n in ns.lengths:
        result=attempt(n,data,ns.timeout,ns.phase,ns.suffix)
        print(json.dumps(result),flush=True)
        if ns.log:
            with ns.log.open("a",encoding="utf8") as f:
                print(json.dumps(result),file=f)
        if result["status"]=="sat":
            break
