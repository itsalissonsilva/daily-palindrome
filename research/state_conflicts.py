"""Necessary state inequalities for an inductive deterministic reader."""
from functools import cache
from itertools import combinations
from collections import defaultdict, Counter

from research.survival_minor import folded, realize, free, add
from research.regular_cegis import image, legal, SEED


def orbit(length):
    w = SEED
    words = []
    for _ in range(length):
        assert not free(realize(w))
        words.append(w)
        w = image(w)
    return words


def contexts(words):
    by_prefix = defaultdict(list)
    for t,w in enumerate(words):
        for i in range(len(w)):
            by_prefix[w[:i]].append((t,w[i:]))
    return by_prefix


@cache
def trace_free(w, limit=25):
    if not legal(w):
        return None
    n = realize(w)
    for i in range(limit+1):
        if free(n):
            return i
        n = add(n)
    return None


def conflict(ctx, a, b, limit=25, swaps=2):
    # Assume a and b lead to the same state. We may exchange them any time.
    choices = [(u,v,t,tail) for u,v in ((a,b),(b,a)) for t,tail in ctx[u]
               if legal(v+tail)]
    choices.sort(key=lambda row:len(row[3]))
    for u,v,t,tail in choices:
        end = trace_free(v+tail,limit)
        if end is not None:
            return t, ((len(u), end),)
    if swaps < 2:
        return None
    for u,v,t,tail in choices:
        w = v+tail
        for j in range(6):
            for p,q in ((a,b),(b,a)):
                if w[:len(p)] != p:
                    continue
                final = q+w[len(p):]
                if (j == 0 and len(p) == len(v)) or not legal(final):
                    continue
                end = trace_free(final,limit)
                if end is not None:
                    return t, ((len(u), j), (len(p), end))
            w = image(w)


def graph(words, limit=25, swaps=2):
    ctx = contexts(words)
    edges = {}
    for a,b in combinations(ctx,2):
        witness = conflict(ctx,a,b,limit,swaps)
        if witness:
            edges[tuple(sorted((a,b)))] = witness
    return edges


def find_clique(edges, steps=30000):
    """Color bounds prune the search. Only a lower bound is used."""
    neighbors = defaultdict(set)
    for a,b in edges:
        neighbors[a].add(b)
        neighbors[b].add(a)
    order = sorted(neighbors, key=lambda a:(-len(neighbors[a]),a))
    adj = [sum(1<<i for i,x in enumerate(order) if x in neighbors[u]) for u in order]
    best = []
    visits = 0
    def extend(p, remaining):
        nonlocal visits, best
        if len(p) > len(best):
            best = p
        if visits >= steps or len(p)+remaining.bit_count() <= len(best):
            return
        visits += 1
        # Construct a greedy coloring using bit sets of non-neighbors.
        uncolored = remaining
        colors = 0
        vertices = []
        while uncolored:
            colors += 1
            available = uncolored
            while available:
                i = available.bit_length()-1
                vertices.append((colors,i))
                uncolored ^= 1<<i
                available &= uncolored & ~adj[i]
        for c,i in reversed(vertices):
            if c+len(p) <= len(best) or visits >= steps:
                return
            extend(p+[i],remaining & adj[i])
            remaining ^= 1<<i
    extend([], (1<<len(order))-1)
    return [order[i] for i in best]

# Each tuple is a prefix of ordinary pair sums before the physical end.
# Computed by searching the conflict graph for the first forty orbit words.
CORE = ((10,), (), (15,), (7,), (2,), (4,), (6,), (1,), (11, 0), (9,), (13,),
        (1,7), (18,), (17,9,9,10), (10,6), (16,), (1,7,11), (5,), (12,), (6,10),
        (4,4), (8,9,7), (2,2), (9,3), (2,2,6), (6,5), (6,10,4), (16,18,14),
        (18,7), (7,16,14), (8,9,9,15), (9,16), (4,4,13,9), (5,10,7),
        (7,16,14,6), (8,9), (2,15,3,2))


def verify(words,a,b,proof):
    """Check a state conflict solely with prefix exchanges and integer addition."""
    t,moves = proof
    z = words[t]
    for m,steps in moves:
        u,v = (a,b) if z[:m] == a else (b,a)
        assert z[:m] == u
        z = v + z[m:]
        assert legal(z)
        n = realize(z)
        for _ in range(steps):
            n = add(n)
        z = folded(n)
    assert free(realize(z))


def certified_core():
    words = orbit(40)
    ctx = contexts(words)
    assert len(set(CORE)) == len(CORE) == 37
    witnesses = {}
    for u,v in combinations(sorted(CORE),2):
        a,b = sorted((u,v),key=lambda p:list(ctx).index(p))
        proof = conflict(ctx, a,b)
        assert proof is not None
        verify(words,a,b,proof)
        witnesses[u,v] = proof
    return witnesses


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    result = certified_core()
    print("Distinct states",len(CORE),"conflicts",len(result))
    for (a,b),(t,path) in result.items():
        if len(path)>1:
            print("Two substitutions",a,b,t,path)
