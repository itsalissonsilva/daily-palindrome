"""Exact period-48 projection on a physical strip with an open inner boundary."""
from collections import defaultdict
from .cut_language import START, table


def step(edges):
    return {(19*i+p,19*j+y):z for (i,j),s in edges.items() for (p,y),z in table(s).items()}


def trim(edges):
    """Remove dangling ends before a more expensive exact walk filter."""
    while True:
        left = {i for i,j in edges}
        right = {j for i,j in edges}
        if left == right:
            return edges
        edges = {(i,j):s for (i,j),s in edges.items() if i in right and j in left}


def cyclic(edges, period=48):
    # i->j lies on a closed walk iff i is reachable from j in period-1 steps.
    out = defaultdict(list)
    for i,j in edges:
        out[i].append(j)
    index = {i:k for k,i in enumerate(out)}
    prev = {i:1<<index[i] for i in out}
    for _ in range(period-1):
        cur = {}
        for i, js in out.items():
            v = prev[js[0]]
            for j in js[1:]:
                v |= prev[j]
            cur[i] = v
        prev = cur
    return {(i,j):s for (i,j),s in edges.items() if (prev[j]>>index[i]) & 1}


def strips(max_width):
    edges = {(17,17): START}
    for w in range(2,max_width+1):
        t = trim(step(edges))
        edges = cyclic(t)
        yield w, len(t), edges


def decode(i, w):
    a = []
    for _ in range(w):
        i, x = divmod(i,19)
        a.append(x)
    return a[::-1]


def trace(edges, length=48):
    out = defaultdict(list)
    for i,j in edges:
        out[i].append(j)
    total = 0
    for i in out:
        now = {i:1}
        for t in range(length):
            new = defaultdict(int)
            for u,d in now.items():
                for v in out[u]:
                    new[v] += d
            now = new
        total += now[i]
    return total


if __name__ == "__main__":
    for w, before, edges in strips(8):
        states = {i for i,j in edges}
        print(w, before, len(states), len(edges), len(set(edges.values())),
              trace(edges) if len(states)<400 else "-", flush=True)
