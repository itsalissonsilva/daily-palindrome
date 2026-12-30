"""Linear reconstruction of the signed, translating twelve-cell wave mod 9."""
from .exceptional_dynamics import codes, scan
from .mixed_seam import C0
from .self_similar_interior import complement, ring_pair

TILE = [9]+C0+[9]+complement(C0)


def add(a, b, sign=1):
    return [(x+sign*y) % 9 for x, y in zip(a, b, strict=True)]


def shift(a):
    # Multiplication by X in Z/9[X]/(X^6+1).
    return [-a[-1] % 9]+a[:-1]


def linear(a):
    s = add(a, shift(a))
    return add(s, s)


def nil(a):
    # I - (X^(-2)-A^8), with A = 2(1+X).
    left = a[2:]+[-v % 9 for v in a[:2]]
    b = a
    for _ in range(8):
        b = linear(b)
    return add(add(a, left, -1), b)


def decode(currents):
    if len(currents) != 8 or any(len(row) != 6 for row in currents):
        raise ValueError("eight half-period currents of length six")
    s = [0]*6
    for k in currents:
        s = add(linear(s), add(shift(k), k, -1))
    value = [0]*6
    for _ in range(6):
        value = add(value, s)
        s = nil(s)
    assert s == [0]*6
    return value


def cyclic_bits(p):
    index = next(i for i, x in enumerate(p) if x != 9)
    return scan(p[index:]+p[:index], 0)[-1]


def current(p):
    q, nxt = ring_pair(p)
    _, _, d = codes(p, cyclic_bits(p), cyclic_bits(p[::-1]))
    f = scan(q, cyclic_bits(q))
    h = scan(q[::-1], cyclic_bits(q[::-1]))[::-1]
    k = [a-b-2*c for a, b, c in zip(f, h[1:]+h[:1], d)]
    assert k[6:] == [-x for x in k[:6]]
    return k[:6], nxt


def verify():
    p = TILE
    currents = []
    for _ in range(8):
        k, p = current(p)
        currents.append(k)
    assert p == TILE[2:]+TILE[:2]
    out = decode(currents)
    assert out == [x % 9 for x in TILE[:6]]
    return currents, out


if __name__ == "__main__":
    k, p = verify()
    print(*k, sep="\n")
    print("Recovered residues", p)
