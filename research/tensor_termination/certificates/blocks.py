"""Exact checks for templates whose blocks repeat t times, t >= 0.

A template lists (most-significant-first word, repeated) pairs.
Polynomials are in increasing degree. No orbit cutoff is used by verify().
"""
from fractions import Fraction
from math import lcm


def require(test, reason):
    if not test:
        raise ValueError(reason)


def normal(values):
    result = list(values)
    while result and not result[-1]:
        result.pop()
    return tuple(result)


def add(p, q):
    a = [0] * max(len(p), len(q))
    for terms in (p, q):
        for i, v in enumerate(terms):
            a[i] += v
    return normal(a)


def scale(p, a):
    return normal(a * v for v in p)


def evaluate(p, z):
    n = 0
    for a in reversed(p):
        n = n * z + a
    return n


def contract(base, template, reverse=False):
    """The bottom row of the product of word matrices is (value, 1)."""
    p = ()
    for word, repeat in (reversed(template) if reverse else template):
        length = len(word)
        if not length:
            continue
        value = evaluate(word if reverse else word[::-1], base)
        if repeat:
            # Append word^t. Multiplication by z^length shifts coefficients.
            a = Fraction(value, base**length - 1)
            p = add((0,) * length + p, (-a,) + (0,) * (length - 1) + (a,))
        else:
            p = add(scale(p, base**length), (value,))
    return p


def no_root(p, base):
    """Decide p(base^t) != 0 for all t, using the integer root theorem."""
    if not p:
        return False
    a = abs(next(c for c in p if c)) * lcm(*(c.denominator for c in p))
    z = 1
    while z <= a:
        if evaluate(p, z) == 0:
            return False
        z *= base
    return True


def verify(base, phases, *, start, affine=None, offset=0):
    """Check reverse-add avoiding palindromes, or F(qm+r)=a_r m+b_r avoiding 1.

    An affine phase represents offset + value(word). The base of the words
    need not be the modulus. The caller supplies the map, not the certificate.
    """
    phases = tuple(tuple((tuple(word), repeat) for word, repeat in row) for row in phases)
    require(type(start) is int and start > 0, "bad entry")
    require(type(base) is int and base >= 2 and phases, "empty or bad radix")
    require(type(offset) is int and offset in (0, 1) and
            (affine is not None or not offset), "bad offset")
    if affine is not None:
        affine = tuple(tuple(pair) for pair in affine)
        require(len(affine) >= 2 and all(
            type(a) is int and type(b) is int and a >= 0 and b >= 0 and
            (b > 0 if r else a + b > 0) for r, (a, b) in enumerate(affine)
        ), "not a positive residue map")
    values = []
    for template in phases:
        for word, repeat in template:
            require(type(repeat) is bool and all(type(d) is int and 0 <= d < base
                                                 for d in word), "bad block")
        for t in (0, 1):
            first = next((w[0] for w, rep in template if w and (t or not rep)), 0)
            require(first, "noncanonical word")
        values.append(add(contract(base, template), (offset,)))
    require(evaluate(values[0], 1) == start, "wrong entry")
    after = values[1:] + [normal(c * base**i for i, c in enumerate(values[0]))]
    for word, p, q in zip(phases, values, after):
        if affine is None:
            rev = contract(base, word, reverse=True)
            require(no_root(add(p, scale(rev, -1)), base), "palindrome phase")
            require(add(p, rev) == q, "incorrect reverse-add edge")
        else:
            require(no_root(add(p, (-1,)), base), "hits 1")
            modulus = len(affine)
            residue = int(evaluate(p, 1)) % modulus
            # Integral sequence with recurrence of order at most deg(p)+1.
            require(all(evaluate(p, base**i) % modulus == residue
                        for i in range(len(p))), "branch depends on t")
            a, b = affine[residue]
            require(add(scale(p, a), (modulus*b - a*residue,)) == scale(q, modulus),
                    "incorrect affine edge")
    return values


def binary_phases():
    def word(*pieces):
        return [(tuple(map(int, w.rstrip("*"))), w.endswith("*")) for w in pieces]

    a = word("1011", "1*", "0100", "0*")
    return [a, word("11", "0*", "1000", "1*", "01"),
            a + word("0"), word("1100", "0*", "101", "1*", "01")]


def controls():
    x = 22
    entry = []
    for _ in range(4):
        word = format(x, "b")
        require(word != word[::-1], "premature binary hit")
        entry.append(word)
        x += int(word[::-1], 2)
    p = verify(2, binary_phases(), start=x)
    # Separate arithmetic control. Odd 3*3^t, encoded as 1 followed by t+1 zeros.
    q = verify(3, [[((1, 0), False), ((0,), True)]], start=3,
               affine=((1, 0), (6, 3)))
    return {"binary_entry": entry + [format(x, "b")],
            "binary_polynomials": [[str(c) for c in v] for v in p],
            "odd_triple_polynomial": [str(c) for c in q[0]]}
