"""Optional synthesis of a decimal prefix conflict clique. All accepted paths are replayed independently."""

from functools import lru_cache
import json
from pathlib import Path

CORE = [[10],[],[15],[7],[2],[4],[6],[1],[11,0],[9],[13],[1,7],[18],[17,9,9,10],[10,6],[16],[1,7,11],[5],[12],[6,10],[4,4],[8,9,7],[2,2],[9,3],[2,2,6],[6,5],[6,10,4],[16,18,14],[18,7],[7,16,14],[8,9,9,15],[9,16],[4,4,13,9],[5,10,7],[7,16,14,6],[8,9],[2,15,3,2]]


def step(n):
    return n + int(str(n)[::-1])


def read(n):
    s = str(n)
    h = len(s)//2
    return tuple(int(s[i])+int(s[-1-i]) for i in range(h)) + ((-1 if len(s)==2*h else -2-int(s[h])),)


def number(w):
    if w[0] == 0 or (len(w)==1 and w[0] in (-1,-2)):
        return None
    a = ''.join(str((x+1)//2) for x in w[:-1])
    z = ''.join(str(x//2) for x in reversed(w[:-1]))
    return int(a+('' if w[-1]==-1 else str(-2-w[-1]))+z)


@lru_cache(maxsize=100000)
def hit(n, immediate):
    if immediate and all(a % 2 == 0 for a in read(n)[:-1]):
        return 0
    for j in range(1,41):
        n = step(n)
        s = str(n)
        if s == s[::-1]:
            return j
    return None


def certificate(a,b,contexts,immediate,rounds=2,horizon=8):
    todo = [(t,w,[]) for t,w in sorted(contexts.get(a,[])+contexts.get(b,[]))]
    visited = set()
    for t,w,path in todo:
        for p,q in ((a,b),(b,a)):
            if w[:len(p)] != p:
                continue
            z = q+w[len(p):]
            if z in visited:
                continue
            visited.add(z)
            n = number(z)
            if n is None:
                continue
            end = hit(n,immediate)
            if end is not None:
                return [t,path+[[len(p),end]]]
            if len(path)+1 < rounds:
                for j in range(horizon+1):
                    if j==0 and len(p)==len(q):
                        n = step(n)
                        continue
                    x = read(n)
                    if x[:len(a)]==a or x[:len(b)]==b:
                        todo.append((t,x,path+[[len(p),j]]))
                    n = step(n)
    return None


def synthesize(immediate):
    C = {}
    n = 196
    for t in range(62):
        w = read(n)
        for j in range(min(7,len(w))):
            C.setdefault(w[:j],[]).append((t,w))
        n = step(n)
    P = list(map(tuple,CORE))
    proofs = []
    for j,a in enumerate(P):
        for i,b in enumerate(P[:j]):
            h = certificate(a,b,C,immediate)
            assert h, (a,b)
            proofs.append([j,i,*h])
    print('Prior bound',len(P),len(proofs),flush=True)
    for a in C:
        if a in P:
            continue
        more = []
        for i in reversed(range(len(P))):
            b = P[i]
            h = certificate(a,b,C,immediate) or certificate(a,b,C,immediate,3,15)
            if not h:
                break
            more.append([len(P),i,*h])
        else:
            proofs.extend(more)
            P.append(a)
            print('Added', a,flush=True)
    p = Path(__file__).with_name('clique.json' if immediate else 'positive.json')
    p.write_text(json.dumps(dict(prefixes=P,proofs=proofs),separators=(',',':'))+'\n',encoding='utf-8')
    print(len(P),len(proofs))


if __name__ == '__main__':
    synthesize(True)
    synthesize(False)
