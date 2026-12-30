"""Ordered event counts. Exact degree-two reconstruction and an all-degree family."""
from collections import Counter, defaultdict
from itertools import combinations
from research.singular_certificate import add, free, labels, row
from research.survival_minor import realize


def deck(a, k):
    return Counter(combinations(a, k))


def alternatives(a):
    """All different physical event words with identical first two levels.

    The first event is forced by the initial marker. For a proposed next e,
    one copy of (e,f) is consumed for every remaining occurrence of f.
    """
    counts = Counter(a)
    pairs = deck(a, 2)
    choices = defaultdict(list)
    for e in counts:
        if not e[0]:
            choices[e[1:5]].append(e)
    w = [a[0]]
    counts[a[0]] -= 1
    # The initial marker occurs exactly once. Its pair coordinates are fixed
    # by the letter counts. They are never consulted during the recursion.
    def walk(state):
        if len(w) == len(a):
            if tuple(w) != a:
                out = tuple(w)
                n = realize(tuple(e[5] for e in out))
                assert tuple(labels(n)) == out
                assert Counter(out) == Counter(a) and deck(out, 2) == deck(a, 2)
                yield out
            return
        g, low, high, pending = state
        for e in choices[state]:
            s, r = e[-2:]
            if counts[e] == 0 or (r == 2 and len(w)+1 != len(a)):
                continue
            counts[e] -= 1
            if all(pairs[e,f] >= n for f,n in counts.items()):
                for f,n in counts.items():
                    pairs[e,f] -= n
                w.append(e)
                yield from walk((g,(s+low)//10,r,(s+r)%10 if g else 0))
                w.pop()
                for f,n in counts.items():
                    pairs[e,f] += n
            counts[e] += 1
    if len(a) > 1:
        _, g, low, _, _, s, r = a[0]
        yield from walk((g,(s+low)//10,r,(s+r)%10 if g else 0))


def finite_obstruction():
    n = 196
    found = Counter()
    for t in range(160):
        assert not free(n)
        a = tuple(labels(n))
        for b in alternatives(a):
            found[t] += 1
            assert deck(a, 3) != deck(b, 3)
            alt = realize(tuple(e[5] for e in b))
            if t == 40:
                assert alt == 23624355321344342632
            for _ in range(50):
                assert not free(alt)
                alt = add(alt)
        n = add(n)
    assert found == {40:1, 104:1, 134:1, 135:1, 150:5, 158:1}
    print("Distinct degree-two alternatives by orbit time", dict(found))
    print("All ten differ at degree three. Each survives the first 50 input tests.")


def examples():
    a,b = (0,), (2,)
    for k in range(1,5):
        a,b = a+b,b+a
        left,right = (realize((5,11,3)+z+(19,)) for z in (a,b))
        x,y = (tuple(labels(n)) for n in (left,right))
        assert all(deck(x,i) == deck(y,i) for i in range(k+1))
        assert deck(x,k+1) != deck(y,k+1)
        for _ in range(2):
            assert not free(left) and not free(right)
            left,right = add(left),add(right)
        assert free(left) and not free(right)
    print("Checked ordered counts and first free separation for k=1,2,3,4.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for the exact comparisons")
    examples()
    finite_obstruction()
