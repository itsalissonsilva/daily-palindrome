"""Inspect a normal order-four magic square as a directed controller."""
from argparse import ArgumentParser
from csv import DictReader
from fractions import Fraction as F
from itertools import permutations
from pathlib import Path
from math import comb
import json
from thresholds import graph, thresholds, EXAMPLES

N=range(4)
ROOT=Path(__file__).resolve().parent


def read_keys():
    with (ROOT/'orientations.csv').open(encoding='utf8',newline='') as f:
        return {tuple(map(int,r['matrix'].split())):r for r in DictReader(f)}


def determinant_moments(m):
    # Taylor derivatives of det(I - exp_entrywise(tM)) by ordinary
    # permutation expansion and the Leibniz rule, including diagonal zeros.
    total=[0]*5
    for p in permutations(N):
        sign=(-1)**sum(a>b for j,b in enumerate(p) for a in p[:j])
        acc=[sign,0,0,0,0]
        for i,j in enumerate(p):
            v=m[4*i+j]
            term=[int(i==j)-1,-v,-v**2,-v**3,-v**4]
            acc=[sum(comb(k,h)*acc[h]*term[k-h] for h in range(k+1))
                 for k in range(5)]
        total=[u+v for u,v in zip(total,acc)]
    return total


def cycles(m):
    for k in range(1,5):
        for p in permutations(N,k):
            if p[0]==min(p):
                yield F(sum(m[4*p[j]+p[(j+1)%k]] for j in range(k)),k),tuple(i+1 for i in p)


def describe(m,cost=31):
    rows=read_keys()
    m=tuple(m)
    if m not in rows:
        raise ValueError("Enter the 16 entries of a normal order-four magic square in row order")
    r=rows[m]
    refl=tuple(m[4*i+3-j] for i in N for j in N)
    value=determinant_moments(m)
    assert value[4]==int(r['K4'])
    low=min(cycles(m))
    high=max(cycles(m))
    maximum=2*high[0]-cost
    return dict(matrix=[m[i:i+4] for i in range(0,16,4)], census_orbit=int(r['orbit']),
        apd_degree=r['degree'],apd_absolute_first_value=int(r['abs_first']),
        transfer_derivatives=value, K4=value[4], direction_bit=int(r['direction_bit']),
        order_32_key=sorted((value[4],int(rows[refl]['K4']))),
        min_cycle_mean=str(low[0]),min_cycle=low[1],max_cycle_mean=str(high[0]),
        max_cycle=high[1],cost=cost,maximum_drift=str(maximum),
        strongly_terminating_all_inputs=maximum<0,
        thresholds=[thresholds(graph(m,cost),i) for i in N])


def audit():
    rows=read_keys()
    assert len(rows)==7040
    classes={}
    with (ROOT/'magic'/'census.tsv').open(encoding='utf8',newline='') as f:
        base=list(DictReader(f,delimiter='\t'))
    assert len(base)==880
    for b in base:
        x=tuple(map(int,b['square'].split()))
        for m,prefix in [(x,''),(tuple(x[4*i+3-j] for i in N for j in N),'mirror_')]:
            key=int(rows[m]['K4'])
            assert int(b['APD'])>0
            pair=b[prefix+'joint'],b[prefix+'orbit']
            assert classes.setdefault(key,pair)==pair
    assert len(set(classes.values()))==len(classes)==296
    for m,r in rows.items():
        if r['orientation'] in ('0','1'):
            value=determinant_moments(m)
            assert value[:2]==[-3,-34] and value[4]==int(r['K4'])
    print("Independent derivatives and joint histogram match on both choices of diagonal for 880 squares")


if __name__=='__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("entries",type=int,nargs="*",help="16 entries in row order")
    parser.add_argument("--cost",type=int,default=31,help="Subtract this cost from twice the entry")
    parser.add_argument("--audit",action="store_true")
    args=parser.parse_args()
    if args.audit:
        audit()
    elif args.entries:
        print(json.dumps(describe(args.entries,args.cost),indent=2))
    else:
        print(json.dumps({k:describe(m,args.cost) for k,m in EXAMPLES.items()},indent=2))
