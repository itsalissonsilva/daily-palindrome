"""Constructive solution of the boundary equations modulo 9.
The modular solution is a relaxation. No decimal carry validity is assumed.
"""
from .three_boundary import operator

CLOCK = 36


def op(word):
    return operator(word + word[:1])


def pointwise(x, y, a=1, b=1):
    return [(a*u+b*v) % 9 for u, v in zip(x, y, strict=True)]


def split_masks():
    # Phase zero uses t=0 throughout. F[0] is fixed by the exterior.
    f = {0: [0, 1, 0, 0]*9, 1: [1, 1, 0, 0]*9, 2: [1, 0, 0, 0]*9}
    # Binary threshold expansion of a 4-periodic and a 9-periodic word.
    for stride, pattern in ((24, [0, 4, 5, 1]), (27, [0, 4, 7, 6, 4, 1, 3, 4, 4])):
        for k in range(1, max(pattern)+1):
            index = 1 + stride*k
            assert index not in f
            f[index] = [int(pattern[i % len(pattern)] >= k) for i in range(CLOCK)]
    return [f.get(i, [0]*CLOCK) for i in range(max(f)+2)]


def construct():
    f = split_masks()
    m = len(f)-1
    left = [0, 4, 2, 3]*9
    incoming = [0, 0, 0, 1]*9
    required = pointwise(left, pointwise(incoming, f[0], 1, -1), 2, 1)
    r = [4, 1, 1]*12
    aggregate = [0]*CLOCK
    for word in reversed(f[1:]):
        aggregate = pointwise(word, op(aggregate))
    s = pointwise(pointwise(op(aggregate), aggregate, 1, -1), f[0], 1, 1)
    assert pointwise(op(s), s, 1, -1) == pointwise(r, required, 2, -1)

    # Recover the spatial columns, with p[-1] and p[m] prescribed.
    p = [None]*(m+1)
    p[m] = [r[(i+m+1) % CLOCK] for i in range(CLOCK)]
    k = [pointwise(a, b, 1, -1) for a, b in zip(f, f[1:])]
    k.append([0]*CLOCK)
    for j in reversed(range(m)):
        p[j] = pointwise(op(p[j+1]), pointwise(k[j+1], k[j], 1, -1), 1, 5)
    assert pointwise(op(p[0]), k[0], 2, 1) == required
    # Independent forward verification with the boundary carries included.
    for j in range(m):
        before = p[j-1] if j else left
        a = f[j-1] if j else incoming
        for t in range(CLOCK):
            q = p[j][t]+before[t]
            y = 2*q + a[t] + f[j+1][t] - 20*f[j][t]
            assert y % 9 == p[j][(t+1) % CLOCK]
    # At column 1 the low incoming bit is zero and the outgoing bit is one.
    # The two nonzero residues force growth codes 2 and 5 under D = 0.
    assert p[0][0] + p[1][0] == 7 and [a[0] for a in f[:3]] == [0, 1, 1]
    return p, f


if __name__ == "__main__":
    p, f = construct()
    print("period", CLOCK, "interior columns before tile", len(p)-1)
    print("residues at the first column", p[0])
    print("stay mask at the next column", f[1])
