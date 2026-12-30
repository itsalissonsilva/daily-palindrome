"""Exact survival and hitting thresholds on an integer-weighted graph."""
from fractions import Fraction as F
from collections import Counter
import csv
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent


EXAMPLES = {'M':(1,7,14,12,9,15,4,6,8,2,13,11,16,10,3,5),
            'N':(12,14,7,1,6,4,15,9,11,13,2,8,5,3,10,16)}


def thresholds(graph, source):
    """Lists of (destination,increment) at every vertex, no dead ends."""
    if any(not edges for edges in graph.values()):
        raise ValueError('supply at least one move at each state')
    survive = None
    reach = 0
    negative = False

    def stem(v, states, total, low):
        nonlocal reach, negative, survive
        reach = max(reach,-low)

        def cycle(at, visited, cost, deficit):
            nonlocal survive, negative
            for w, a in graph[at]:
                b = cost + a
                c = min(deficit, b)
                if w==v:
                    if b<0:
                        negative = True
                    else:
                        need = 1-min(low,total+c)
                        survive = need if survive is None else min(survive,need)
                elif w not in visited:
                    cycle(w,visited | {w},b,c)

        cycle(v,{v},0,0)
        for w,a in graph[v]:
            if w not in states:
                stem(w,states | {w},total+a,min(low,total+a))
    stem(source,{source},0,0)
    return dict(least_survivor=survive, largest_hitting_start=None if negative else reach)


def graph(m, offset=31):
    return {i:[(j,2*m[4*i+j]-offset) for j in range(4)] for i in range(4)}


def study():
    raw = {}
    summary = Counter()
    seen = set()
    tests = 0
    with (ROOT/'orientations.csv').open(encoding='utf8',newline='') as data:
        for row in csv.DictReader(data):
            hi,lo = F(row['max_mean']),F(row['min_mean'])
            case = 'strict' if 2*hi<31 else 'neutral' if 2*hi==31 else 'expanding'
            summary[case] += 1
            m=tuple(map(int,row['matrix'].split()))
            i=sorted(range(4),key=lambda x:m[5*x])
            canon=tuple(m[4*a+b] for a in i for b in i)
            if canon in seen:
                continue
            seen.add(canon)
            for p in range(4):
                q=thresholds(graph(m),p)
                assert (q['least_survivor'] is None) == (case=='strict')
                assert q['largest_hitting_start'] is None and 2*lo<31
                tests+=1
    assert len(seen)==592
    for name,m in EXAMPLES.items():
        raw[name]=[thresholds(graph(m),p) for p in range(4)]
    assert all(x['least_survivor'] is None for x in raw['M'])
    assert all(x['least_survivor'] is not None for x in raw['N'])
    return dict(oriented_counts=summary,threshold_checks=tests,examples=raw)


if __name__=='__main__':
    result=study()
    assert json.loads((ROOT/'thresholds.json').read_text(encoding='utf8'))==result
    print("Energy thresholds passed",result)
