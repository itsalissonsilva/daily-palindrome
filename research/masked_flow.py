"""Compose three unrestricted folded scans and solve the masked dual LP."""
from array import array
from collections import Counter
from functools import cache
from research.singular_certificate import labels

START = ()
EVEN = 19
ROOT = (START, START, START, 0, None)


@cache
def scan(t, s):
    # Read a pair or a physical end. An odd end 20+d records middle digit d.
    if t == START:
        if s in (0,19,20):
            return ()
        return tuple(((1,) + label[1:], q, state)
                     for u in ((0,0,0,0),(1,0,1,1))
                     for label, q, state in scan(u,s))
    g, a, b, h = t
    if s < 19:
        f, low = divmod(s+a, 10)
        result = []
        for e in (0,1):
            carry, hi = divmod(s+e, 10)
            if carry == b:
                result.append(((0,*t,s,e), (low + (h if g else hi),),
                                (g,f,e,hi if g else 0)))
        return tuple(result)
    if s == EVEN:
        if a != b:
            return ()
        out = (20+h,) if g else (EVEN,)
    else:
        c, y = divmod(2*(s-20)+a, 10)
        if c != b:
            return ()
        out = (y+h, EVEN) if g else (20+y,)
    return (((0,*t,s,2),out,None),)



@cache
def advance(t, seq):
    if not seq:
        return ((t, (), ()),)
    return tuple((v, (e,) + events, q + out)
                 for e, q, u in scan(t, seq[0])
                 for v, events, out in advance(u, seq[1:]))


@cache
def high(seq):
    return int(any(10 <= s < 19 or s >= 25 for s in seq))


def arcs(node):
    r, t, v, mask, mode = node
    for s in range(30):
        for e, q, u in scan(r, s):
            first = mask | high((s,)) | (high(q) << 1)
            for b, ls, z in advance(t, q):
                second = first | (high(z) << 2)
                for w, _, y in advance(v, z):
                    new = second | (high(y) << 3)
                    for kind in ((0, 1) if mode is None else (mode,)):
                        if not kind and (new & 8):
                            continue
                        if u is None:
                            if new == (15 if kind else 7):
                                yield ROOT, e, ls if kind else ()
                        else:
                            yield (u, b, w, new, kind), e, ls if kind else ()


def graph():
    import numpy as np
    from scipy.sparse import csr_matrix
    from scipy.sparse.csgraph import breadth_first_order
    ids = {ROOT: 0}
    events = {}
    nodes, raw = [ROOT], array('i')
    for i, node in enumerate(nodes):
        for target, e, ls in arcs(node):
            j = ids.setdefault(target, len(ids))
            if j == len(nodes):
                nodes.append(target)
            raw.extend((i, j, events.setdefault(e, len(events)),
                        events.setdefault(ls[0], len(events)) if ls else -1,
                        events.setdefault(ls[1], len(events)) if len(ls) > 1 else -1))
    edges = np.frombuffer(raw, dtype=np.int32).reshape((-1,5))
    n = len(nodes)
    print('Reachable', n, len(edges), flush=True)
    rev = csr_matrix((np.ones(len(edges), dtype=bool), (edges[:,1],edges[:,0])), shape=(n,n))
    live = np.zeros(n, dtype=bool)
    live[breadth_first_order(rev, 0, return_predecessors=False)] = True
    edges = edges[live[edges[:,1]]]
    assert live[edges[:,0]].all()
    edges[:,:2] = (live.cumsum()-1)[edges[:,:2]]
    nodes = [node for node in nodes if live[ids[node]]]
    used = np.zeros(len(events)+1, dtype=bool)
    used[edges[:,2:]] = True
    remap = used.cumsum()-1
    remap[-1] = -1
    edges[:,2:] = remap[edges[:,2:]]
    events = [e for e in events if used[events[e]]]
    print('Trimmed', len(nodes), len(edges), 'labels', len(events), flush=True)
    return nodes, events, edges


def system(nodes, events, edges):
    import numpy as np
    from scipy.sparse import coo_matrix
    cols, rows, vals = [], [], []
    for k, sign in enumerate((1,-1,1,-1,-1)):
        keep = np.flatnonzero(edges[:,k] >= (1 if k < 2 else 0))
        cols.append(keep.astype(np.int32))
        rows.append(edges[keep,k] + (-1 if k < 2 else len(nodes)-1))
        vals.append(np.full(len(keep), sign, dtype=np.int64))
    target = Counter(labels(196))
    assert set(target) <= set(events)
    rhs = np.zeros(len(nodes)-1+len(events), dtype=np.int64)
    rhs[len(nodes)-1:] = [target[e] for e in events]
    mat = coo_matrix((np.concatenate(vals), (np.concatenate(rows),np.concatenate(cols))),
                     shape=(len(rhs),len(edges))).tocsc()
    mat.eliminate_zeros()
    return mat, rhs


def check_flow(nodes, events, edges, flow, scale):
    """Verify the full integral system, including every unused coordinate."""
    import numpy as np
    mat, rhs = system(nodes, events, edges)
    x = np.zeros(len(edges), dtype=np.int64)
    assert 0 < scale < 2**55 and sum(flow.values()) < 2**55
    for j, weight in flow.items():
        assert 0 <= j < len(x) and type(weight) is int and weight > 0
        x[j] = weight
    assert np.array_equal(mat @ x, scale * rhs)
    print("Integral flow", len(flow), "nonzero edges,", mat.shape[0], "equalities, scale", scale)


def replay(nodes, events, edges):
    """Lift the twelve complete input words to a circulation of the full graph."""
    import numpy as np
    from research.masked_certificate import SEEDS, SCALE, verify, status
    from research.singular_certificate import add
    verify()
    assert (1, 1, 0, 1, 1, 13, 0) in events
    offset = np.r_[0, np.cumsum(np.bincount(edges[:,0], minlength=len(nodes)))]
    assert np.all(edges[1:,0] >= edges[:-1,0])
    ids = {e: i for i,e in enumerate(events)}
    flow = Counter()
    for n in SEEDS:
        paths = [(0, [], ())]
        for e in labels(n):
            new = []
            for i, trace, seen in paths:
                for j in range(offset[i],offset[i+1]):
                    _, dest, first, a, b = edges[j]
                    if first == ids[e]:
                        continuation = tuple(events[k] for k in (a,b) if k >= 0)
                        new.append((int(dest), trace + [j], seen + continuation))
            paths = new
        (dest, path, output), = paths
        assert dest == 0
        assert output == (tuple(labels(add(n))) if status(n) else ())
        flow.update(path)
    check_flow(nodes, events, edges, flow, SCALE)


def discover(nodes, events, edges):
    """Find sparse integer supports and check them against the unrestricted system."""
    import numpy as np
    from scipy.sparse import csr_matrix, hstack
    from scipy.sparse.csgraph import shortest_path
    from scipy.optimize import Bounds, LinearConstraint, milp
    i, j = edges[:,:2].T
    adj = csr_matrix((np.ones(len(i), dtype=bool), (i,j)), shape=(len(nodes),)*2)
    f = shortest_path(adj, indices=0, unweighted=True)
    b = shortest_path(adj.T, indices=0, unweighted=True)
    length = f[i] + 1 + b[j]
    # Prioritize edges on short accepting walks. No label whitelist is used.
    # Paths supported on these edges can themselves be longer than the threshold.
    for bound in sorted(set(length)):
        sub = np.flatnonzero(length <= bound)
        mat, rhs = system(nodes, events, edges[sub])
        active = (mat.getnnz(axis=1) > 0) | (rhs != 0)
        aug = hstack((mat[active,:], -rhs[active,None]), format='csc')
        lb = np.zeros(aug.shape[1])
        lb[-1] = 1
        result = milp(np.ones(len(lb)), integrality=np.ones(len(lb)),
                      bounds=Bounds(lb, np.inf), constraints=LinearConstraint(aug, 0, 0))
        if result.x is None:
            continue
        x = [int(round(a)) for a in result.x]
        flow = {int(j): w for j,w in zip(sub,x[:-1]) if w}
        print("Support found with distance bound", int(bound))
        check_flow(nodes, events, edges, flow, x[-1])
        return
    raise RuntimeError("No support found. This is not an infeasibility proof.")


if __name__ == "__main__":
    from argparse import ArgumentParser
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--find", action="store_true", help="also rediscover a dual with SciPy")
    if not __debug__:
        raise RuntimeError("Enable assertions for verification")
    args = parser.parse_args()
    data = graph()
    replay(*data)
    if args.find:
        discover(*data)
