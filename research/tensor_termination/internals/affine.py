"""Growth degree for graph-constrained scalar rational affine transformations.

Call classify(edges, sources, targets, point=None) on hashable vertex names.
Edges are tuples (u,v,a,b) with integer, decimal-string or Fraction coefficients.
A result of -1 denotes the empty language. All costs are one.
"""

from fractions import Fraction as Q
from collections import defaultdict
from itertools import product
from pathlib import Path
import json

ID = Q(1), Q(0)
EXP = 'exponential'


def compose(f, g):
    a,b = f
    c,d = g
    return a*c, a*d+b


def inv(f):
    return 1/f[0], -f[1]/f[0]


def act(f, x):
    return f[0]*x+f[1]


def factor(a):
    val = {}
    for x, sign in [(a.numerator,1), (a.denominator,-1)]:
        p = 2
        while p*p <= x:
            while x % p == 0:
                val[p] = val.get(p,0)+sign
                x //= p
            p += 1
        if x > 1:
            val[x] = sign
    return val


def rank(slopes):
    pivots = {}
    for a in sorted(slopes):
        vec = {k:Q(v) for k,v in factor(a).items()}
        while vec:
            p = min(vec)
            z = vec[p]
            if p not in pivots:
                pivots[p] = {k:x/z for k,x in vec.items()}
                break
            for k,x in pivots[p].items():
                vec[k] = vec.get(k,0)-z*x
                if not vec[k]:
                    del vec[k]
    return len(pivots)


def reach(start, edges):
    seen = set(start)
    while True:
        more = {v for u,v,*_ in edges if u in seen}-seen
        if not more:
            return seen
        seen.update(more)


def structure(chart_edges):
    nontrivial = sorted({f for f in chart_edges if f != ID})
    if not nontrivial:
        return None
    if all(a==1 for a,b in nontrivial):
        return ('T', None, set())
    center = next(b/(1-a) for a,b in nontrivial if a!=1)
    if not all(act(f,center)==center for f in nontrivial):
        return EXP
    return ('D', center, {a for a,b in nontrivial})


def positive(edges, starts, ends, point):
    live = reach(starts, edges) & reach(ends, [(v,u) for u,v,f in edges])
    if not live:
        return -1
    edges = [(u,v,f) for u,v,f in edges if u in live and v in live]
    below = {v: reach([v], edges) for v in live}
    comp = {v:frozenset(w for w in below[v] if v in below[w]) for v in live}
    charts, kinds = {}, {}
    for component in set(comp.values()):
        internal = [(u,v,f) for u,v,f in edges if u in component and v in component]
        start = next(iter(component))
        charts[start] = ID
        while any(v not in charts for v in component):
            for u,v,f in internal:
                if u in charts and v not in charts:
                    charts[v] = compose(f,charts[u])
        kind = structure([compose(inv(charts[v]),compose(f,charts[u])) for u,v,f in internal])
        if kind==EXP:
            return EXP
        kinds[component] = kind
    back = defaultdict(list)
    for u,v,f in edges:
        if comp[u]!=comp[v]:
            connector = compose(inv(charts[v]), compose(f,charts[u]))
            back[comp[v]].append((comp[u],connector))

    def routes(c, P, blocks):
        kind = kinds[c]
        if kind:
            tag, center, slopes = kind
            y = act(P, center) if tag=='D' else None
            if blocks and blocks[-1][:2] == (tag,y):
                blocks = blocks[:-1]+[(tag, y, slopes | blocks[-1][2])]
            else:
                blocks = blocks+[(tag,y,slopes)]
        for start in c & starts:
            active = blocks
            if point is not None:
                value = act(compose(P,inv(charts[start])),point)
                while active and active[-1][:2]==('D',value):
                    active = active[:-1]
            yield sum(1 if tag=='T' else rank(a) for tag,y,a in active)
        for prev,g in back[c]:
            yield from routes(prev,compose(P,g),blocks)

    return max(d for q in live & ends for d in routes(comp[q],charts[q],[]))


def classify(edges, sources, targets, point=None):
    edges = [(u,v,Q(a),Q(b)) for u,v,a,b in edges]
    sources, targets = set(sources), set(targets)
    allowed = reach(sources, edges)
    parts = [(sources,None if point is None else Q(point))]
    positive_edges = []
    for u,v,a,b in edges:
        if not a:
            if u in allowed:
                parts.append(({v},b))
            continue
        for eps in (1,-1):
            nxt = eps if a>0 else -eps
            positive_edges.append(((u,eps),(v,nxt),(abs(a),nxt*b)))
    outputs = {(v,s) for v in targets for s in (1,-1)}
    best = -1
    for seeds,initial in parts:
        d = positive(positive_edges,{(p,1) for p in seeds},outputs,initial)
        if d==EXP:
            return EXP
        best = max(best,d)
    return best


def ball(edges, sources, targets, n, point=None):
    layer = {(v,ID) for v in sources}
    seen = set()
    out = []
    table = defaultdict(list)
    for u,v,a,b in edges:
        table[u].append((v,(Q(a),Q(b))))
    for i in range(n+1):
        seen.update(f if point is None else act(f,Q(point)) for v,f in layer if v in targets)
        out.append(len(seen))
        if i<n:
            layer = {(w,compose(h,g)) for v,g in layer for w,h in table[v]}
    return out


def samples():
    base = [(0,0,2,0),(1,1,4,0)]
    cases = {
        'empty': ([],0,1,-1,-1),
        'identity': ([],0,0,0,0),
        'one_center': ([(0,0,2,0),(0,0,3,0)],0,0,2,0),
        'two_centers': ([(0,0,2,0),(0,0,2,-1)],0,0,EXP,EXP),
        'same_center_phases': (base+[(0,1,1,0)],0,1,1,0),
        'shifted_phases': (base+[(0,1,1,1)],0,1,2,1),
        'three_phases': ([(0,0,2,0),(0,1,1,0),(1,1,1,1),(1,2,1,0),(2,2,2,0)],0,2,3,2),
        'reflections': ([(0,0,-1,0),(0,0,-1,2)],0,0,1,1),
        'reset': ([(0,0,2,0),(0,0,2,1),(0,1,0,4),(1,1,2,-4)],0,1,0,0),
        'free_after_reset': ([(0,1,0,1),(1,1,2,0),(1,1,2,1)],0,1,EXP,EXP),
        'root_changes': ([(0,1,2,1),(1,0,Q(1,2),Q(-1,2)),(1,1,2,-1)],0,0,1,0),
        'classical': ([(0,0,Q(1,2),0),(0,0,Q(3,2),Q(1,2))],0,0,EXP,EXP),
        'contracting_binary': ([(0,0,Q(1,2),0),(0,0,Q(1,2),Q(1,2))],0,0,EXP,EXP),
        'unit_translation': ([(0,0,1,1)],0,0,1,1),
        'rank_union': ([(0,0,6,0),(0,0,10,0),(0,1,1,0),(1,1,15,0)],0,1,3,0)
    }
    out = {}
    for name,(edges,s,t,d,x) in cases.items():
        item = {}
        for tag,point,answer in [('maps',None,d),('orbit',0,x)]:
            k = classify(edges,{s},{t},point)
            assert k==answer, (name,point,k,answer)
            counts = ball(edges,{s},{t},10,point)
            if name=='classical' and point is None:
                assert counts == [2**(i+1)-1 for i in range(11)]
            if name in ['two_centers','contracting_binary'] and point is None:
                assert counts == [2**(i+1)-1 for i in range(11)]
            item[tag] = dict(degree=k,ball=counts)
        out[name] = item
    return out


def check_pairs():
    """At one state compare with the elementary commuting-pair criterion."""
    maps = [(Q(a),Q(b)) for a,b in product((Q(1,2),Q(2,3),1,2,3,6),(-2,0,1,2))]
    total = 0
    for f,g in product(maps, repeat=2):
        edges = [(0,0,*f),(0,0,*g)]
        answer = classify(edges,[0],[0])
        if compose(f,g)!=compose(g,f):
            assert answer==EXP
        elif f[0]==g[0]==1:
            assert answer==int(f!=ID or g!=ID)
        else:
            # Within this small alphabet all multiplicative dependencies
            # between two nonunits use the same slope or its reciprocal.
            a,b=f[0],g[0]
            assert answer == 1 + int(a!=1 and b!=1 and a!=b and a*b!=1)
        total += 1
    return total


def report():
    return dict(examples=samples(),ordered_pairs=check_pairs())


if __name__ == "__main__":
    assert __debug__
    data=report()
    assert (Path(__file__).with_suffix('.json')).read_bytes() == (json.dumps(data,sort_keys=True,indent=2)+'\n').encode()
    print("Affine classification passed",len(data['examples']),"examples and",data['ordered_pairs'],"ordered pairs")
