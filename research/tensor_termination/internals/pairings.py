"""Audit the opposite-state pairings starting only from the oriented census."""

from collections import Counter, defaultdict
from itertools import permutations
from pathlib import Path
import csv
import json

ROOT = Path(__file__).resolve().parent
V = range(4)
P = list(permutations(V))
K = [p for p in P if all(p[p[i]]==i and p[i]!=i for i in V)]
K.insert(0,tuple(V))
assert len(K)==4 and all(tuple(p[q[i]] for i in V) in K for p in K for q in K)


def canon(x):
    p = sorted(V, key=lambda i:x[5*i])
    return min(tuple(x[4*i+j] for i in p for j in p),
               tuple(x[4*j+i] for i in p for j in p))


def pairing_job():
    bycanon, count = {}, Counter()
    bylabel, byorbit = {}, defaultdict(set)
    bydegree, byapd = {}, {}
    with (ROOT / 'orientations.csv').open(encoding='utf8',newline='') as f:
        for r in csv.DictReader(f):
            x=tuple(map(int,r['matrix'].split()))
            label=int(r['K4'])
            c=canon(x)
            assert bycanon.setdefault(c,label)==label
            assert bylabel.setdefault(label,c)==c
            count[label]+=1
            byorbit[int(r['orbit'])].add(label)
            bydegree[label]=r['degree']
            byapd[label]=r['apd_id']
    edges=Counter(tuple(sorted(o)) for o in byorbit.values())
    assert set(edges.values())=={4} and len(edges)==220
    components=set()
    for m,label in bycanon.items():
        group=set()
        for p in K:
            v=tuple(m[4*i+p[j]] for i in V for j in V)
            if sum(v[5*i] for i in V)==34:
                group.add(bycanon[canon(v)])
        assert len(group) in (2,4)
        assert count[label]==16*(len(group)-1)
        assert group=={label}|{j for pair in edges if label in pair for j in pair}
        assert len({byapd[l] for l in group})==1
        components.add(tuple(sorted(group)))
    sizes=Counter(map(len,components))
    assert sizes=={2:112,4:18}
    assert sum(s*freq for s,freq in sizes.items())==len(bycanon)==296
    profile=Counter((bydegree[c[0]],len(c)) for c in components)
    return dict(sizes={str(k):v for k,v in sorted(sizes.items())},
                by_degree={str(k):v for k,v in sorted(profile.items())},
                component_lists=list(map(list,sorted(components))),
                oriented_class_sizes={str(k):v for k,v in sorted(Counter(count.values()).items())})


if __name__=='__main__':
    result = pairing_job()
    assert result == json.loads((ROOT/'pairings.json').read_text(encoding='utf8'))
    print("Opposite-state pairings passed",result['sizes'])
