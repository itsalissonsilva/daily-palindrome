"""A triangular Hankel minor for any persistent observable through 196.

Run python -B -m research.survival_minor. The list gives (time, cut).
"""
from research.singular_certificate import add, free, row


CUTS = ((2,1), (0,1), (8,1), (9,1), (9,2), (4,2), (1,1), (0,0),
        (4,1), (5,1), (5,2), (6,1), (6,2), (8,2), (9,3), (3,1), (2,2))


def folded(n):
    p = row(n)
    k = len(p)//2
    return p[:k] + ((20 + p[k]//2 if len(p)%2 else 19),)


def realize(w):
    first = ''.join(str((s+1)//2) for s in w[:-1])
    mid = str(w[-1]-20) if w[-1] > 19 else ''
    last = ''.join(str(s//2) for s in w[:-1][::-1])
    n = int(first + mid + last)
    assert n > 0 and folded(n) == w
    return n


def check():
    seeds = [196]
    for _ in range(9):
        seeds.append(add(seeds[-1]))
    words = [folded(n) for n in seeds]
    cuts = [(words[t][:k], words[t][k:]) for t,k in CUTS]
    assert len(cuts) == len({u for u,v in cuts}) == len({v for u,v in cuts}) == 17
    illegal = []
    times = []
    for i,(u,v) in enumerate(cuts):
        assert u + v == words[CUTS[i][0]]
        for j in range(i+1, len(cuts)):
            w = u + cuts[j][1]
            if w[0] in (0, 19, 20):
                illegal.append((i,j))
                continue
            n = realize(w)
            for t in range(16):
                if free(n):
                    times.append(t)
                    break
                n = add(n)
            else:
                raise AssertionError((i,j,w))
    assert illegal == [(7,12),(7,16)]
    assert len(times) == 134 and max(times) == 15
    print("17 diagonal orbit words, 134 eventually free crosses and 2 illegal crosses")
    print("Without the empty prefix, the remaining 16 by 16 minor uses only legal rows.")
    for i,(u,v) in enumerate(cuts):
        if i == 7:
            continue
        assert u and u[0] > 0


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for verification")
    check()
