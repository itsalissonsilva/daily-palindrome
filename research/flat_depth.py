"""Exact controls for LYC-055 through LYC-057. Pure integer arithmetic."""
from itertools import product

from research.first_depth import edges, first, realize, row, step

S = (0, 0, 10)
G = (0, 1, 1)
LEFT = (4, 17)
BLOCK = (16, 2, 2, 9, 10, 13, 10, 11, 3, 1, 8, 17)
RIGHT = (16, 2, 2, 14, 0, 0, 5, 0, 4, 12, 2, 11, 17)
EXAMPLES = {
    "030100": 115251000000152510,
    "050200": 115403000000203510,
    "009030": 12000115255251000010,
    "030320": 120301527725102010,
}


def flat(p):
    return len(p) >= 2 and p == (1,) + (2,)*(len(p)-2) + (1,)


def split_parent_check(limit=7):
    """Exhaust both directions of the parent characterization at small widths."""
    total = hits = 0
    for length in range(1,limit+1):
        for h in product(range(19), repeat=(length+1)//2):
            if not h[0] or (length%2 and h[-1]%2):
                continue
            p = h + h[:length//2][::-1]
            v = row(step(realize(p)))
            expect = p[0] == 10 and set(p) <= {1,10}
            if flat(v) != expect or (expect and len(v)!=length+1):
                raise ArithmeticError(p,v)
            hits += int(expect)
            total += 1
    return total,hits


def advance(s, q, positive):
    """The last item is the unshifted polynomial symbol. Newest layer first."""
    if len(s) == 1:
        d = q-s[0]
        if -1 <= d <= 10:
            yield (9-d if d in (-1,10) else d,)
        return
    for u,frame in edges(s[0],q):
        if u or not positive:
            for t in advance(s[1:],u,positive):
                yield (frame,)+t


def center(state):
    p = 2*state[-1]
    if not 0 <= p <= 18:
        return None
    for a,b,_ in reversed(state[:-1]):
        carry,digit = divmod(p+a,10)
        if carry != b:
            return None
        p = 2*digit
    return p


def states(k):
    group = set(advance((S,)*k+(0,),10,True))
    todo = list(group)
    for s in todo:
        for q in (1,10):
            for t in advance(s,q,False):
                if t not in group:
                    group.add(t)
                    todo.append(t)
    if any(center(s) == 10 for s in group):
        raise ArithmeticError(k)
    return group


def scan(group,word):
    for q in word:
        group = {t for s in group for _,t in edges(s,q)}
    return group


def no_parent():
    """All one-step predecessors of the starting row die, for any block count."""
    x = scan({S,G},LEFT)
    seen = set()
    while frozenset(x) not in seen:
        seen.add(frozenset(x))
        if any(a==b for a,b,_ in scan(x,RIGHT)):
            raise ArithmeticError("center")
        x = scan(x,BLOCK)
    return len(seen)


def survivors(k):
    """Count binary prefixes once per word, even with multiple inverse paths."""
    start = frozenset(advance((S,)*k+(0,),10,True))
    sets = [start]
    graph = []
    for subset in sets:
        targets = []
        for q in (1,10):
            dest = frozenset(v for s in subset for v in advance(s,q,False))
            if dest:
                if dest not in sets:
                    sets.append(dest)
                targets.append(sets.index(dest))
        graph.append(targets)

    def extend(v):
        return [sum(v[j] for j in e) for e in graph]

    v = [1]*len(graph)
    for _ in range(12):
        v = extend(v)
    if any(2*x > 5*y for x,y in zip(extend(extend(v)),v)):
        raise ArithmeticError("two-letter bound",k)
    group = set().union(*sets)
    for q in (10,1,10,1,10,1):
        group = {v for s in group for v in advance(s,q,False)}
    if group:
        raise ArithmeticError("alternating flags survived",k)
    return len(sets),v[0],extend(v)[0]


def pump(m):
    w = LEFT + BLOCK*m + RIGHT
    width = 2*len(w)
    n = realize(w+w[::-1]) + 2*(10**(width-1)-1)
    if row(n)!=w+w[::-1]:
        raise ArithmeticError("split")
    if (n-55)%99 and (m-1)%33==0:
        raise ArithmeticError("initial residue")
    j = 3*width+2
    trace = []
    outer = []
    for d in range(8):
        p = row(n)
        outer.append(p[0])
        if m>=67 and (m-1)%33==0:
            if not (2*len(p)+348 <= j+d <= 4*len(p)-1412
                    and n%11==0 and n%9==196*pow(2,j+d,9)%9):
                raise ArithmeticError("age or residue",m,d)
        if d == 7:
            if not flat(p) or len(p)!=width+3:
                raise ArithmeticError(m,d)
            break
        # Large-pair witnesses outside the repeated block survive insertion.
        if max(p[:14]+p[14+12*(m-1):len(p)//2+1]) < 10:
            raise ArithmeticError("early F",m,d)
        y = step(n)
        ds = str(y)[::-1]
        c = [0]
        for q in p:
            c.append((q+c[-1])//10)

        def frame(i):
            return c[i],c[len(p)-i],int(ds[len(p)-i]) if c[-1] else 10

        if m >= 2 and frame(14)!=frame(26):
            raise ArithmeticError("open seam",m,d)
        trace.append(frame(14))
        n = y
    if outer != [4,9,10,1,2,5,10,1]:
        raise ArithmeticError("outer trace",outer)
    return trace


def possible_growth(word):
    choices = set(range(-1,11))
    for q in word:
        choices = {t[0] for z in choices for t in advance((z,),q,False)}
    return bool(choices)


def predecessors(word):
    paths = {((a,b,10),()) for a,b in product(range(2),repeat=2)}
    for q in word:
        paths = {(z,w+(u,)) for s,w in paths for u,z in edges(s,q)}
    return {w for _,w in paths}


def obstruction(word):
    current = {tuple(map(int,word))}
    sizes = []
    for _ in range(4):
        if not current or any(map(possible_growth,current)):
            raise ArithmeticError(word,current)
        sizes.append(len(current))
        current = set().union(*(predecessors(w) for w in current))
    return sizes


def timing(word):
    current = {tuple(map(int,word))}
    allowed = []
    for k in range(4):
        if any(map(possible_growth,current)):
            allowed.append(k)
        if k < 3:
            current = set().union(*(predecessors(w) for w in current))
    return allowed


def conflict():
    cases = [("884783662598",1186060307891929990,260,38,[0,1]),
             ("173733",10517,16,1,[2,3])]
    for word,n,d,i,modes in cases:
        if timing(word) != modes or first(n,d)[0] != d:
            raise ArithmeticError(word)
        for _ in range(d):
            n = step(n)
        if row(n)[i:i+len(word)] != tuple(map(int,word)):
            raise ArithmeticError("misplaced",word)
    return [c[-1] for c in cases]


def factor_review():
    for word,n in EXAMPLES.items():
        width = len(str(n))
        if first(n,3)[:2] != (3,width):
            raise ArithmeticError(n)
        for _ in range(3):
            n = step(n)
        if word not in "".join(map(str,row(n))):
            raise ArithmeticError(n)
    return {w:obstruction(w) for w in EXAMPLES}


def review(task):
    if task == "decimal_flat_parent":
        count,hits = split_parent_check()
        return count,"input rows",dict(flat_images=hits)
    if task == "decimal_even_flat_depth":
        sizes = [len(states(k)) for k in range(4)]
        counts = [survivors(k) for k in range(4)]
        if first(13294938230,4) != (4,12,0):
            raise ArithmeticError("sharpness")
        n = 13294938230
        for _ in range(4):
            n = step(n)
        if not flat(row(n)):
            raise ArithmeticError("wrong target")
        trace = pump(2)
        for m in (67,100):
            if trace != pump(m):
                raise ArithmeticError("different boundary",m)
        return sum(sizes),"inward states",dict(sizes=sizes,cycle=no_parent(),seam=trace,counts=counts)
    if task == "decimal_common_timing":
        return len(EXAMPLES),"sharp obstructions",dict(branches=factor_review(),modes=conflict())
    raise ValueError(task)


if __name__ == "__main__":
    for name in ("decimal_flat_parent","decimal_even_flat_depth","decimal_common_timing"):
        print(name,review(name))
