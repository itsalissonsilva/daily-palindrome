"""Construct a completely alternating normal magic square of any order n >= 4."""
from collections import Counter
from itertools import permutations
from math import factorial
from pathlib import Path
import argparse
import json


SEEDS = {
    4: [[1,7,14,12],[9,15,4,6],[8,2,13,11],[16,10,3,5]],
    5: [[2,4,11,23,25],[22,24,15,1,3],[7,9,13,17,19],[16,8,21,14,6],[18,20,5,10,12]],
    6: [[22,13,26,15,21,14],[2,27,24,29,1,28],[4,34,5,32,3,33],[12,18,17,20,25,19],[35,11,16,9,30,10],[36,8,23,6,31,7]],
    7: [[40,38,35,7,44,5,6],[26,24,1,48,9,46,21],[16,14,3,43,30,41,28],[39,37,36,4,12,2,45],[10,22,47,8,49,20,19],[27,25,11,34,13,32,33],[17,15,42,31,18,29,23]],
    9: [[56,57,13,54,53,15,52,55,14],[32,19,72,21,20,71,33,31,70],[65,64,22,34,35,24,36,66,23],[26,58,38,27,59,37,25,60,39],[8,9,47,67,68,46,69,7,48],[50,10,63,12,11,62,49,51,61],[41,3,81,1,2,80,42,40,79],[74,73,4,75,44,6,45,43,5],[17,76,29,78,77,28,18,16,30]]
}

# Zero-based column indices. Each center contributes a pair of endpoints.
TRIPLES = {6: ((5,), (1,3)), 9: ((4,0), (3,6,7,1))}
SHIFTED = {5: (0,4,1,3), 7: (1,3,0,5)}


def labels(order):
    """Return signed indices of corners, top interior and left interior."""
    N=order
    L=2*N-2
    if N%2:
        m=(N-1)//2
        assert m>=5
        x,y=4*m,2
        A=list(range(3*m+1,4*m))
        B=[1]+list(range(m+1,2*m))
        C=list(range(2*m+1,3*m+1))
        D=list(range(3,m+1))+[2*m]
    else:
        m=(N-2)//2
        assert m>=3
        if m%2:
            base=3
            groups=[[4,14],[3,5,6,7],[8,11,13],[9,10,12]]
        else:
            base=2
            groups=[[9],[3,4,5],[6,10],[7,8]]
        r=(m-base)//2
        shift=4*r
        x,y=1+shift,2+shift
        for j,g in enumerate(groups):
            g[:]=[a+shift for a in g]
            for i in range(j*r+1,(j+1)*r+1):
                g.extend([i,L+1-i])
        A,B,C,D=groups
    top=A+[-a for a in B]
    side=C+[-a for a in D]
    assert sorted(map(abs,[x,y]+top+side))==list(range(1,L+1))
    assert len(top)==len(side)==N-2
    P=N*N+1
    def w(i):
        return P-2*i if i>0 else -P-2*i
    assert w(x)+w(y)+sum(map(w,top))==0
    assert w(x)-w(y)+sum(map(w,side))==0
    return x,y,top,side


def check(a, cert):
    n=len(a)
    assert all(len(row)==n for row in a)
    assert sorted(x for row in a for x in row)==list(range(1,n*n+1))
    S=n*(n*n+1)//2
    assert all(sum(row)==S for row in a)
    assert all(sum(col)==S for col in zip(*a))
    assert sum(row[i] for i,row in enumerate(a))==S
    assert sum(row[-1-i] for i,row in enumerate(a))==S
    if cert:
        centers,ends=cert
        assert len(set(centers+ends))==len(centers+ends)
        for row in a:
            assert sorted(row[j] for j in ends)==sorted(row[i]+d for i in centers for d in (-1,1))
    elif n in SHIFTED:
        i,j,k,l=SHIFTED[n]
        for row in a:
            assert sorted([row[i],row[j]])==sorted([row[k]-2,row[l]+2])
    else:
        assert n==4
        assert not signed_terms(a)


def border(a,cert):
    N=len(a)+2
    L=2*N-2
    P=N*N+1
    x,y,t,l=labels(N)
    def value(i):
        return P-i if i>0 else -i
    centers,ends=cert
    triples=[]
    for _ in centers:
        mid=next(i for i in t if i-1 in t and i+1 in t)
        triples.append((mid,mid-1,mid+1))
        for j in triples[-1]:
            t.remove(j)
    ordered=[None]*(N-2)
    for j,(c,u,v) in enumerate(triples):
        ordered[centers[j]]=c
        ordered[ends[2*j]]=u
        ordered[ends[2*j+1]]=v
    top=[value(x)]+[value(t.pop() if i is None else i) for i in ordered]+[value(y)]
    middle=[[value(s)]+[w+L for w in row]+[P-value(s)] for s,row in zip(l,a)]
    bottom=[P-top[-1]]+[P-i for i in top[1:-1]]+[P-top[0]]
    return [top]+middle+[bottom], (tuple(i+1 for i in centers),tuple(i+1 for i in ends))


def construct(n):
    if n<4:
        raise ValueError('A completely alternating normal square requires order at least four')
    base=n if n in SEEDS else 9 if n%2 else 6
    a=[row[:] for row in SEEDS[base]]
    cert=TRIPLES.get(base)
    while len(a)<n:
        a,cert=border(a,cert)
    check(a,cert)
    return a,cert


def signed_terms(a):
    # Signed enumeration by partial column sets without using the certificate.
    data={0:Counter({0:1})}
    for row in a:
        nxt={}
        for mask,counts in data.items():
            for j,x in enumerate(row):
                if (mask>>j)&1:
                    continue
                dest=nxt.setdefault(mask | (1<<j),Counter())
                sign=(-1)**((mask>>(j+1)).bit_count())
                for s,count in counts.items():
                    if count:
                        dest[s+x]+=sign*count
        data=nxt
    return {k:v for k,v in next(iter(data.values())).items() if v}


def replay():
    found=[]
    for first in permutations(range(1,10),3):
        if sum(first)!=15:
            continue
        for second in permutations(sorted(set(range(1,10))-set(first)),3):
            if sum(second)!=15:
                continue
            third=tuple(15-x-y for x,y in zip(first,second))
            sq=(first,second,third)
            if sorted(first+second+third)!=list(range(1,10)):
                continue
            if sum(row[i] for i,row in enumerate(sq))==sum(row[2-i] for i,row in enumerate(sq))==15:
                found.append(sum(v*s*s for s,v in signed_terms(sq).items()))
    assert len(found)==8 and all(k!=0 for k in found)
    for N in range(8,501):
        if N!=9:
            labels(N)
    direct={}
    for n in range(4,14):
        matrix,_=construct(n)
        assert not signed_terms(matrix)
        direct[n]=factorial(n)
    for base in (6,9):
        a,cert=construct(base)
        while len(a)<100:
            a,cert=border(a,cert)
            check(a,cert)
    return dict(order_3_second_moments=sorted(found),histogram_checks=direct,
                consecutive_orders=[4,101],border_checks_through=500)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('order',type=int,nargs='?')
    args=parser.parse_args()
    if args.order is not None:
        a,c=construct(args.order)
        print(json.dumps(dict(square=a,triple_columns_zero_based=c,shifted_zero_based=SHIFTED.get(args.order))))
    else:
        result=replay()
        assert Path(__file__).with_suffix('.json').read_bytes()==(json.dumps(result,indent=2,sort_keys=True)+'\n').encode()
        print('Complete alternation checks passed',result)
