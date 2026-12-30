"""Exact finite replay of the commutator comparisons through time 113."""
from collections import Counter, defaultdict

from research.order_two_threshold import JUMPS, X, Y, signature
from research.singular_certificate import add, free, labels
from research.survival_minor import realize


# Integer weights for the four-dimensional score with a constant threshold.
WEIGHTS = {
    (0, 0, 0, 0, 0, 0, 0): -6,
    (0, 0, 0, 0, 0, 1, 0): -6,
    (0, 0, 0, 0, 0, 1, 1): 1,
    (0, 0, 0, 0, 0, 2, 0): 4,
    (0, 0, 0, 0, 0, 3, 0): 2,
    (0, 0, 0, 0, 0, 5, 0): -1,
    (0, 0, 0, 0, 0, 5, 1): 1,
    (0, 0, 0, 0, 0, 7, 1): 1,
    (0, 0, 0, 0, 0, 8, 0): 2,
    (0, 0, 0, 0, 0, 8, 1): 6,
    (0, 0, 0, 0, 0, 19, 2): -3,
    (0, 0, 0, 1, 0, 9, 1): -1,
    (0, 0, 0, 1, 0, 10, 0): 2,
    (0, 0, 0, 1, 0, 11, 1): -1,
    (0, 0, 0, 1, 0, 13, 1): 3,
    (0, 0, 0, 1, 0, 15, 1): 4,
    (0, 0, 0, 1, 0, 17, 0): -1,
    (0, 0, 0, 1, 0, 17, 1): -2,
    (0, 0, 0, 1, 0, 18, 1): 1,
    (0, 0, 0, 1, 0, 25, 2): 1,
    (0, 0, 1, 0, 0, 0, 1): -4,
    (0, 0, 1, 0, 0, 2, 1): -6,
    (0, 0, 1, 0, 0, 3, 0): 1,
    (0, 0, 1, 0, 0, 4, 0): 4,
    (0, 0, 1, 0, 0, 6, 1): 5,
    (0, 0, 1, 0, 0, 7, 0): 1,
    (0, 0, 1, 0, 0, 7, 1): 1,
    (0, 0, 1, 0, 0, 8, 0): 2,
    (0, 0, 1, 0, 0, 9, 0): -4,
    (0, 0, 1, 1, 0, 9, 1): -1,
    (0, 0, 1, 1, 0, 10, 0): -4,
    (0, 0, 1, 1, 0, 10, 1): 2,
    (0, 0, 1, 1, 0, 11, 0): 4,
    (0, 0, 1, 1, 0, 11, 1): 3,
    (0, 0, 1, 1, 0, 12, 1): 6,
    (0, 0, 1, 1, 0, 13, 1): 2,
    (0, 0, 1, 1, 0, 14, 0): 21,
    (0, 0, 1, 1, 0, 15, 0): -3,
    (0, 0, 1, 1, 0, 18, 0): -5,
    (0, 0, 1, 1, 0, 18, 1): 11,
    (0, 0, 1, 1, 0, 19, 2): -1,
    (0, 0, 1, 1, 0, 28, 2): 6,
    (0, 0, 1, 1, 0, 29, 2): 4,
    (0, 1, 0, 0, 1, 0, 0): -3,
    (0, 1, 0, 0, 1, 3, 1): -2,
    (0, 1, 0, 0, 2, 2, 0): 1,
    (0, 1, 0, 0, 3, 2, 0): -2,
    (0, 1, 0, 0, 5, 0, 1): -1,
    (0, 1, 0, 0, 5, 6, 0): -2,
    (0, 1, 0, 0, 7, 3, 1): 1,
    (0, 1, 0, 0, 8, 3, 0): -2,
    (0, 1, 0, 0, 9, 2, 0): -2,
    (0, 1, 0, 1, 3, 11, 1): -4,
    (0, 1, 0, 1, 4, 12, 0): -3,
    (0, 1, 1, 0, 0, 8, 1): 1,
    (0, 1, 1, 0, 1, 3, 0): -2,
    (0, 1, 1, 0, 2, 8, 1): -2,
    (0, 1, 1, 0, 3, 9, 0): 3,
    (0, 1, 1, 0, 6, 4, 1): 2,
    (0, 1, 1, 0, 8, 3, 1): -1,
    (0, 1, 1, 1, 5, 14, 0): 3,
    (0, 1, 1, 1, 7, 11, 1): -1,
    (0, 1, 1, 1, 7, 15, 1): 1,
    (0, 1, 1, 1, 8, 10, 1): -3,
    (0, 1, 1, 1, 8, 12, 1): 1,
    (0, 1, 1, 1, 9, 11, 1): 2,
    (1, 0, 0, 0, 0, 4, 0): -1,
    (1, 0, 0, 0, 0, 4, 1): 1,
    (1, 0, 0, 0, 0, 8, 1): 1,
}


def replay():
    records = {}
    graph = []
    def follow(branch, start, n, stop, control):
        for t in range(start, stop+1):
            assert free(n) == (control and t == stop)
            records[branch, t] = tuple(labels(n))
            if t < stop:
                graph.append(((branch, t), (branch, t+1)))
            n = add(n)
    for start in (0, 40, 83, 86):
        follow(start, start, 196 if not start else realize(JUMPS[start]), 113, False)
    comparisons = []
    for branch, t, i, delay in ((0, 30, 2, 10), (86, 95, 14, 18)):
        w = records[branch, t]
        assert w[i:i+2] == ((X,Y) if t == 30 else (Y,X))
        v = w[:i] + w[i:i+2][::-1] + w[i+2:]
        n = realize(tuple(e[5] for e in v))
        follow(-t, t, n, t+delay, True)
        assert records[-t, t] == v
        comparisons.append(((branch,t), (-t,t)))
    for branch, t, i, j in ((0,40,5,7), (40,83,6,8), (83,86,9,14)):
        w = records[branch, t]
        v = records[t, t]
        assert w[i:i+2] == w[j:j+2][::-1]
        assert v == w[:i] + w[j:j+2] + w[i+2:j] + w[i:i+2] + w[j+2:]
        assert signature(w) == signature(v)
        comparisons.append(((branch,t), (t,t)))
    groups = defaultdict(list)
    for key, word in records.items():
        groups[tuple(sorted(Counter(word).items()))].append(key)
    assert len(records) == 277 and len(groups) == 272
    assert {frozenset(g) for g in groups.values() if len(g)>1} == set(map(frozenset, comparisons))
    return records, graph, comparisons, groups


def entry(word, reverse=False):
    """Entry (1,2) of the two-dimensional triangular product."""
    a, h = 1, 0
    for e in word:
        if e == X or (not reverse and e == (0,0,0,0,0,9,0)):
            h += a
        elif e == Y or (not reverse and e == (0,0,0,0,0,6,0)):
            h *= 2
        elif reverse and e == (1,0,0,0,0,1,0):
            a = -a
    return h


def constant_cut(word):
    return 2 + sum(WEIGHTS.get(e, 0) for e in word) + 4*entry(word, True)


def verify():
    records, graph, comparisons, groups = replay()
    print(len(records), 'rows,', len(graph), 'actual additions,', len(groups), 'histograms')
    for reverse in (False, True):
        score = {key: entry(w, reverse) for key, w in records.items()}
        accepted = {key for key in records if key[0] == 0 or (reverse and key[0] > 0)}
        cuts = {}
        for hist, keys in groups.items():
            below = [score[key] for key in keys if key not in accepted]
            above = [score[key] for key in keys if key in accepted]
            cuts[hist] = max(below) if below else min(above)-1
            assert all((score[key] > cuts[hist]) == (key in accepted) for key in keys)
        assert (0,0) in accepted and all(a not in accepted or b in accepted for a,b in graph)
        diff = tuple(score[a]-score[b] for a,b in comparisons)
        assert diff == ((1,1,0,0,0) if reverse else (1,-1,2,0,0))
        print('Prefix reversal' if reverse else 'First break', diff)
    margins = [constant_cut(w)*(1 if branch >= 0 else -1)
               for (branch, t), w in records.items()]
    assert min(margins) >= 1
    for x, score, delay in ((35232223253, 8, 12), (1000206827388999999095750, 17, 292)):
        assert constant_cut(tuple(labels(x))) == score
        for _ in range(delay):
            assert not free(x)
            x = add(x)
        assert free(x)
    print('Constant threshold, minimum signed margin', min(margins))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions for the exact comparisons')
    verify()
