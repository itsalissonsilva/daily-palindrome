"""Whole-word backward tests. No external data or solver required."""
from collections import defaultdict
from functools import lru_cache
from itertools import product


def step(n):
    return n + int(str(n)[::-1])


def row(n):
    s = str(n)
    return tuple(int(a)+int(b) for a, b in zip(s, s[::-1]))


def realize(p):
    """Split a symmetric row into real digits with a positive leading digit."""
    digits = [0]*len(p)
    for i in range((len(p)+1)//2):
        digits[i], digits[-1-i] = (p[i]+1)//2, p[i]//2
    n = int("".join(map(str, digits)))
    if n <= 0 or row(n) != tuple(p):
        raise ValueError(p)
    return n


def growth_parent(q):
    """One non-free parent of width W-1, or None if none exists, for a free row."""
    if not q or not q[0] or q != q[::-1] or not all(0 <= t <= 9 for t in q):
        raise ValueError(q)
    if len(q) % 2 and q[len(q)//2] % 2:
        raise ValueError("odd center")
    x = [0]
    for t in q:
        x.append(t-x[-1])
        if x[-1] < 0:
            return None
    if x[-1]:
        return None
    p = x[1:-1]
    if len(p) == 1 and p[0] % 2 == 0:
        return None  # a single input digit has even pair sum
    p[0] += 9
    if len(p) > 1:
        p[-1] += 9
    if len(p) > 1 and len(p) % 2:
        mid = len(p)//2
        p[mid] += 9*(p[mid] % 2)
    n = realize(p)
    if row(step(n)) != tuple(q) or max(row(n)) < 10:
        raise ArithmeticError(q, p)
    return n


def encode(n):
    p = row(n)
    y = step(n)
    if len(str(y)) != len(p)+1:
        raise ValueError("width did not grow")
    c = [0]
    for t in p:
        c.append((t+c[-1])//10)
    z = [0]+[t+c[i+1]-10*c[-1-i] for i,t in enumerate(p)]
    def flip(x):
        return 9-x if x in (-1,10) else x
    q = row(y)
    for i in range(len(p)):
        if not (-1 <= z[i+1] <= 10 and z[-1-i] == flip(z[i+1])
                and q[i] == z[i]+flip(z[i+1])):
            raise ArithmeticError(n, z)
    return z


@lru_cache(None)
def edges(frame, q):
    """Inward step of a single layer. 10 is the sentinel for unchanged width."""
    a,b,h = frame
    result = []
    for u,e in product(range(19),range(2)):
        f,lo = divmod(u+a,10)
        top,hi = divmod(u+e,10)
        if top == b and q == lo+(hi if h == 10 else h):
            result.append((u,(f,e,10 if h == 10 else hi)))
    return tuple(result)


def send(state, q):
    if not state:
        yield ()
        return
    for u,frame in edges(state[0], q):
        for rest in send(state[1:],u):
            yield (frame,)+rest


def graph(k):
    """One growth followed by k stays. Merge the possible oldest frames only."""
    start = frozenset([((0,0,10),)*k+((0,1,1),)])
    states, index, adj = [start], {start:0}, []
    for group in states:
        targets = []
        for q in range(10):
            parts = defaultdict(set)
            for s in group:
                for t in send(s,q):
                    parts[t[:-1]].add(t)
            for part in parts.values():
                g = frozenset(part)
                if g not in index:
                    index[g] = len(states)
                    states.append(g)
                # Keep repeated entries for different output letters.
                targets.append(index[g])
        adj.append(targets)
    return adj


def certificate(k):
    adj = graph(k)
    def multiply(v):
        return [sum(v[j] for j in a) for a in adj]
    v = [1]*len(adj)
    for _ in range(6):
        v = multiply(v)
    if any(10*a > 67*b for a,b in zip(multiply(v),v)):
        raise ArithmeticError(k)
    return len(adj),v[0]


def first(seed, limit):
    n, stays = seed, None
    for t in range(limit+1):
        q = row(n)
        if max(q) <= 9:
            return t,len(q),stays
        y = step(n)
        if len(str(y)) > len(q):
            encode(n)
            stays = 0
        elif stays is not None:
            stays += 1
        n = y
    raise ValueError("no failure within limit")


def replay():
    n = 196
    for i in range(2116):
        q = row(n)
        if max(q) < 10:
            raise ArithmeticError(i)
        if i < 2115:
            n = step(n)
    if (len(q),q[0]) != (882,12):
        raise ArithmeticError(q)
    cases = [first(s,10) for s in (79,549,99,9029)]
    if [s for t,w,s in cases] != list(range(4)) or min(t for t,w,s in cases) < 4:
        raise ArithmeticError(cases)
    control = first(1000206827388999999095750,293)
    if control != (292,132,0):
        raise ArithmeticError(control)
    return cases,control


def census():
    """All carry-free folded rows up through width eight, brute parent comparison."""
    hits = set()
    for size in range(1,8):
        for letters in product(range(19),repeat=(size+1)//2):
            if not letters[0] or (size%2 and letters[-1]%2):
                continue
            p = letters+letters[:size//2][::-1]
            n = realize(p)
            q = row(step(n))
            if len(q) == size+1 and max(q) < 10:
                hits.add(q)
    count = 0
    for size in range(1,9):
        for letters in product(range(10),repeat=(size+1)//2):
            if not letters[0] or (size%2 and letters[-1]%2):
                continue
            q = letters+letters[:size//2][::-1]
            if (growth_parent(q) is not None) != (q in hits):
                raise ArithmeticError(q)
            count += 1
    return count,len(hits)


def branching(m, mask):
    """A two-step first failure with the residues at times 6m through 6m+2."""
    if m < 734 or m % 36 != 14 or not 0 < mask < 2**((m-2)//4):
        raise ValueError(m,mask)
    half = [5,5]
    for i in range((m-2)//4):
        half.extend([0,10,10,0] if mask >> i & 1 else [5]*4)
    n = realize(half+half[::-1])
    for i,r in enumerate([88,77,55]):
        p = row(n)
        if not (n%99 == r and 2*len(p)+348 <= 6*m+i <= 4*len(p)-1412):
            raise ArithmeticError(m,i)
        if (max(p) < 10) != (i == 2):
            raise ArithmeticError(m,i)
        n = step(n)
    if p != (1,)+(2,)*(2*m-1)+(1,):
        raise ArithmeticError(m)
    return n


def family():
    def scan(S,word):
        for q in word:
            S = {t for s in S for t in send(s,q)}
        return S
    sizes = []
    for k in range(3):
        start = ((0,0,10),)*k+((0,1,1),)
        base = scan({start},[5,5])
        if scan(base,[5]*4) != base or scan(base,[0,10,10]):
            raise ArithmeticError(k)
        sizes.append(len(base))
    for m in [734,770]:
        last = 1 << ((m-2)//4-1)
        if len({branching(m,b) for b in [1,3,last,last*2-1]}) != 1:
            raise ArithmeticError(m)
    # The bound two on ancestry of the first row is sharp.
    p = [1,6,4,17,6,14]
    n = realize(p+p[::-1])
    if row(step(step(n)))[:6] != (5,5,0,10,10,0) or first(n,4) != (4,13,0):
        raise ArithmeticError(n)
    return sizes,n


def review(task):
    if task == "decimal_depth_family":
        sizes,n = family()
        return 3,"growth timings",dict(sizes=sizes,sharp=n)
    if task == "decimal_free_growth":
        count,hits = census()
        return count,"carry-free rows",dict(growth_images=hits)
    if task == "decimal_growth_code":
        certs = [certificate(k) for k in range(4)]
        return sum(s for s,v in certs),"reachable groups",dict(certificates=certs)
    if task == "decimal_depth_cut":
        cases,control = replay()
        return 2116,"196 inputs",dict(witnesses=cases,control=control)
    raise ValueError(task)


if __name__ == "__main__":
    for task in ("decimal_free_growth","decimal_growth_code","decimal_depth_cut","decimal_depth_family"):
        print(task,review(task))
