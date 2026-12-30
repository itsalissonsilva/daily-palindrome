"""Exact decimal GS dynamics from residues, threshold signs and runs of 9."""
from dataclasses import dataclass


def scan(values, bit):
    """9 copies a bit. Every other symbol resets it."""
    out = []
    for x in values:
        if x != 9:
            bit = int(x > 9)
        out.append(bit)
    return out


def codes(p, lo=0, hi=0):
    f = scan(p, lo)
    b = scan(p[::-1], hi)[::-1]
    d = [r-l for l, r in zip(f, b)]
    u = [x+l-10*r for x, l, r in zip(p, f, b)]
    v = [x+r-10*l for x, l, r in zip(p, f, b)]
    return u, v, d


def stay(q, lo=0, hi=0):
    """Use the two reset traces. Return the raw row and outgoing bits."""
    f = scan(q, lo)
    h = scan(q[::-1], hi)[::-1]
    y = []
    for j, x in enumerate(q):
        a = f[j-1] if j else lo
        b = h[j+1] if j+1 < len(q) else hi
        residue = (2*x+a+b-f[j]-h[j]) % 9
        # XOR selects the lift. Only even residue-zero needs another decision.
        if (a ^ b) != residue % 2:
            value = residue+9
        elif residue:
            value = residue
        else:
            value = 18*int((x+a) % 10 == 9)
        assert (value == 9) == (a != b and x % 5 == 4)
        y.append(value)
    return y, f, h


@dataclass
class Pair:
    q: list
    y: list
    k: list
    d: list
    mixed_stay: list


def step(p):
    if p != p[::-1] or p[0] != 17 or not all(0 <= x <= 18 for x in p):
        raise ValueError("symmetric row with exterior 17 required")
    if len(p) % 2 and p[len(p)//2] % 2:
        raise ValueError("odd center")
    u, v, d = codes(p)
    q = [x+y for x, y in zip([0]+u, v+[0])]
    out, f, h = stay(q)
    k = [a-b-2*c for a, b, c in zip(f, h[1:], d)]
    assert all(abs(x) <= 1 for x in k)
    return Pair(q, out, k, d, [a ^ b for a, b in zip(f, h)])


def advance(p, currents):
    """Iterate the forced linear equation over Z/9 on expanding finite words."""
    r = [x % 9 for x in p]
    for k in currents:
        if len(r) != len(k):
            raise ValueError("current length")
        r = [(2*(a+b)+c-d) % 9
             for a, b, c, d in zip([0]+r, r+[0], [0]+k, k+[0])]
    return r


def ordinary_defects(residues, currents):
    """Necessary threshold test for three consecutive nonzero residues."""
    for j in range(1, len(residues)-1):
        a, b, c = residues[j-1:j+2]
        if a*b*c and a+b != 9 and b+c != 9:
            if currents[j] != int(a+b >= 10)-int(b+c >= 10):
                yield j
