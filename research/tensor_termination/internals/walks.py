"""Classify all orientations using signed principal minors and weighted cycles."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
import csv
import io
import json
from pathlib import Path
import runpy

ROOT = Path(__file__).resolve().parent
setup = runpy.run_path(str(ROOT.parent / 'magic' / 'main.py'))
generate, d4 = setup['normal_squares'], setup['dihedral']
N = range(4)
subsets = [s for j in range(1,5) for s in combinations(N,j)]
terms = [(s,[(setup['sign'](p)*(-1)**len(s), tuple(4*i+j for i,j in zip(s,p)))
             for p in permutations(s)]) for s in subsets]
cyc = [(len(s),tuple(4*i+j for i,j in zip(r,r[1:]+r[:1])))
       for s in subsets for p in permutations(s[1:]) for r in [(s[0],)+p]]


def sort_diag(m):
    p = sorted(N, key=lambda i: m[5*i])
    return tuple(m[4*i+j] for i in p for j in p)


def trans(m):
    return tuple(m[4*j+i] for i in N for j in N)


def packed(c):
    return tuple(sorted((k,v) for k,v in c.items() if v))


def study(raw):
    m = sort_diag(raw)
    principal, det = [], Counter()
    for s, group in terms:
        c = Counter()
        for sign, cells in group:
            total = sum(m[i] for i in cells)
            c[total] += sign
            det[len(s),total] += sign
        principal.append(packed(c))
    walk = packed(det)
    hist = principal[-1]
    assert dict(hist) == setup['signed_histogram'](raw)
    degree, value = setup['appearance'](raw)
    cycle = tuple(sorted((k, sum(m[i] for i in cells)) for k,cells in cyc))
    lo = min(F(x,k) for k,x in cycle)
    hi = max(F(x,k) for k,x in cycle)
    for fn,b in [(min,lo),(max,hi)]:
        assert fn(F(x,k) for (k,x),v in walk) == b
        short = min(k for k,x in cycle if F(x,k)==b)
        assert det[short,int(b*short)] == -sum(1 for k,x in cycle if k==short and F(x,k)==b)
    def face(b):
        return tuple((k,v) for (k,x),v in walk if F(x,k)==b)
    absolute = min(hist, tuple((k,-v) for k,v in hist))
    undirected = min(m, trans(m))
    return dict(order=degree, first=(degree,value), apd=hist, absolute=absolute,
                transfer=walk, unmarked_cycles=cycle, marked=tuple(principal),
                unlabeled=m, reversal=undirected,
                low=str(lo), high=str(hi), interval=(str(lo),str(hi)),
                faces=(str(lo),str(hi),face(lo),face(hi)))


def stats(items):
    return {k:len(set(i[k] for i in items)) for k in items[0]}


def examples(data, a, b):
    found = {}
    for m,s in data.items():
        key = s[a]
        if key in found:
            q = found[key]
            if data[q][b] != s[b]:
                return [q,m]
        else:
            found[key] = m
    return None


def vec(r,p):
    return tuple(sum(c*x**p for (k,x),c in r['transfer'] if k==j) for j in range(1,5))


def arithmetic(data, orbits):
    moment = {m:[vec(r,k) for k in range(6)] for m,r in data.items()}
    def counts(f):
        return [len(set(f.values())),len({tuple(sorted({f[x] for x in o})) for o in orbits})]
    features = {}
    for j in range(6):
        features['all_coefficients_order_'+str(j)] = {m:v[j] for m,v in moment.items()}
        features['all_jets_through_'+str(j)] = {m:tuple(v[:j+1]) for m,v in moment.items()}
        features['single_order_'+str(j)] = {m:sum(v[j]) for m,v in moment.items()}
        features['principal3_order_'+str(j)] = {m:-v[j][2] for m,v in moment.items()}
    k4 = features['single_order_4']
    R = {m:r['reversal'] for m,r in data.items()}
    assert len({(k4[x],R[x]) for x in data})==len(set(k4.values()))==len(set(R.values()))==296
    assert counts(features['all_jets_through_3'])[0]<296
    assert counts(k4)==[296,220]
    # Independently recover det(I-zW) from ordered, closed walks via Newton's formula.
    for m,r in data.items():
        q=[Counter({0:1})]+[Counter({x:c for (j,x),c in r['transfer'] if j==k}) for k in range(1,5)]
        traces = [None]
        for k in range(1,5):
            walks = Counter(sum(m[4*v[i-1]+v[i]] for i in range(k)) for v in product(N,repeat=k))
            traces.append(walks)
            acc=Counter({x:k*c for x,c in q[k].items()})
            for i in range(1,k+1):
                for a,b in q[k-i].items():
                    for x,y in traces[i].items():
                        acc[a+x]+=b*y
            assert not packed(acc)
    # All cells are distinct, so each cell-permutation orbit has 32 members.
    group = setup['group32']()
    bygroup = {}
    bypair = {}
    for m in generate():
        standard = min(tuple(m[i] for i in g) for g in group)
        pair = tuple(sorted(set(k4[sort_diag(x)] for x in d4(m))))
        assert len(pair)==2 and bygroup.setdefault(standard,pair)==pair
        assert bypair.setdefault(pair,standard)==standard
    assert len(bygroup)==len(bypair)==220
    jets = features['all_jets_through_3']
    hit={}
    collision=None
    for m,k in jets.items():
        prior=hit.setdefault(k,m)
        if k4[prior]!=k4[m]:
            collision=dict(matrices=[prior,m], common_jet=k, K4=[k4[prior],k4[m]])
            break
    assert collision
    # An orientation bit can be chosen by the order of the two entries
    # between the vertices with the least and second least diagonal weights.
    assert len({(k4[m],m[1]<m[4]) for m in data})==len(data)==592
    return dict(feature_counts={k:counts(v) for k,v in features.items()},
                first_collision=collision, group_size=len(group),paired_classes=len(bypair),
                groups_by_degree=Counter(data[sort_diag(m)]['order'] for m in bygroup),
                k4_range=[min(k4.values()),max(k4.values())]),k4


def census():
    data = {}
    orbits = []
    for m in sorted(generate()):
        orb = list(d4(m))
        assert len(set(orb)) == 8
        for x in orb:
            key = sort_diag(x)
            data.setdefault(key, None)
            if data[key] is None:
                data[key] = study(x)
        orbits.append([sort_diag(x) for x in orb])
    assert len(orbits) == 880
    d = [data[x] for orb in orbits for x in orb]
    assert len(d)==7040
    rows = list(data.values())
    counts = stats(rows)
    folds = {k: len({tuple(sorted({data[x][k] for x in o})) for o in orbits}) for k in rows[0]}
    splits = {k:dict(Counter(len({data[x][k] for x in o}) for o in orbits)) for k in rows[0]}
    keys = ['order','first','apd','absolute','transfer','unmarked_cycles','marked','unlabeled',
            'reversal','interval','faces','high']
    freq = {a:{b:len({(r[a],r[b]) for r in rows}) for b in keys} for a in keys}
    witnesses = {a+' vs '+b:examples(data,a,b) for a,b in
                 [('apd','high'),('transfer','reversal'),('marked','reversal'),
                  ('unmarked_cycles','transfer'),('transfer','unmarked_cycles')]}
    orbitdiff = {}
    for o in orbits:
        a,b=o[:2]
        if data[a]['high'] != data[b]['high'] and data[a]['order'] not in orbitdiff:
            orbitdiff[data[a]['order']]=[dict(m=m,**data[m]) for m in (a,b)]
    groups = {}
    for degree in ('3','4','infinite'):
        block = [r for r in d if r['order']==degree]
        groups[degree] = dict(n=len(block),classes=stats(block),
                               maxima=Counter(r['high'] for r in block))
    arithmetic_checks, k4 = arithmetic(data,orbits)
    table=io.StringIO()
    columns=['order','first','apd','transfer','marked','unmarked_cycles','unlabeled','reversal','faces']
    code={c:{v:i+1 for i,v in enumerate(sorted({r[c] for r in rows}))} for c in columns}
    w=csv.writer(table,lineterminator='\n')
    w.writerow(['orbit','orientation','matrix','degree','abs_first','min_mean','max_mean','K4','direction_bit']+
               [c+'_id' for c in columns])
    for i,m in enumerate(sorted(generate()),1):
        for j,x in enumerate(d4(m)):
            r=data[sort_diag(x)]
            key=sort_diag(x)
            w.writerow([i,j,' '.join(map(str,x)),r['order'],r['first'][1],r['low'],r['high'],k4[key],int(key[1]<key[4])]+
                       [code[c][r[c]] for c in columns])
    return dict(counts=counts,arithmetic=arithmetic_checks,orbit_profiles=folds,orientation_split=splits,
                by_degree=groups,joint_classes=freq,examples=witnesses,
                rotated_examples=orbitdiff), table.getvalue()


if __name__ == "__main__":
    result, table = census()
    assert (ROOT / 'walks.json').read_bytes()==(json.dumps(result,indent=2,sort_keys=True)+'\n').encode()
    assert (ROOT / 'orientations.csv').read_bytes()==table.encode()
    print('Transfer census passed',result['counts'])
