"""Exact short collisions of ordered event counts and the third survival test.

Run python -B -m research.short_signatures from the project root.
The general estimates and the proof of the switch rule are in SHORT_SIGNATURES.md.
"""
from collections import Counter
from math import comb

from research.singular_certificate import add, free, labels
from research.survival_minor import folded, realize


# Exponents in products of (1 - z^i), from Borwein and Mossinghoff, Table 1.
# Each row is checked algebraically below.
EXPONENTS = (
    (1,),
    (1, 2),
    (1, 2, 3),
    (1, 2, 3, 5),
    (1, 2, 3, 4, 5),
    (1, 2, 3, 4, 5, 7),
    (1, 2, 3, 4, 5, 7, 8),
    (1, 2, 3, 4, 5, 7, 8, 11),
    (1, 2, 3, 4, 5, 6, 7, 9, 11),
    (1, 2, 3, 4, 5, 6, 7, 9, 11, 13),
    (1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13),
    (1, 2, 3, 4, 5, 6, 7, 9, 11, 13, 15, 17),
    (1, 2, 3, 4, 5, 6, 7, 9, 11, 13, 15, 17, 19),
    (1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 15, 17, 19),
    (1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 16, 17, 23),
    (1, 2, 3, 4, 5, 7, 7, 9, 10, 11, 12, 13, 16, 17, 19, 23),
    (1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 16, 17, 19, 23, 25),
    (1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 15, 16, 17, 19, 21, 23, 25),
    (1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29),
    (1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 15, 16, 17, 19, 21, 23, 25, 27, 29, 31),
)


def template(exponents):
    a = [1]
    for i in exponents:
        a = [s - t for s, t in zip(a + [0]*i, [0]*i + a)]
    assert a[0] == 1 and set(a) <= {-1, 0, 1}
    for j in range(len(exponents) + 1):
        moment = sum(c * comb(i, j) for i, c in enumerate(a))
        assert (moment != 0) == (j == len(exponents))
    return tuple(a)


def substitute(pair, signs, common=()):
    u, v = pair
    left = ''.join(u if s == 1 or i in common else v for i, s in enumerate(signs))
    right = ''.join(u if s == -1 or i in common else v for i, s in enumerate(signs))
    return left, right


def switched(pair, signs):
    """A guaranteed first difference in degree 2h+1 for order at least h+2."""
    a = [0] * (2*len(signs) - 1)
    a[::2] = signs
    def low_sum(value):
        indices = [i for i, c in enumerate(a) if c == value]
        return sum(i*(len(indices)-1-j) for j, i in enumerate(indices))
    coefficient = low_sum(1) - low_sum(-1)
    return substitute(pair, a, (1,) if coefficient == 0 else ())


def counts(word, level):
    result = Counter({(): 1})
    for a in word:
        for b, count in tuple(result.items()):
            if len(b) < level:
                result[b + (a,)] += count
    return result


def compare(u, v, k):
    diff = counts(u, k+1)
    diff.subtract(counts(v, k+1))
    assert {len(a) for a, value in diff.items() if value} == {k+1}


def check_lift(pair, k):
    assert pair[0][0] == '0' and pair[1][0] == '1'
    assert len(pair[0]) == len(pair[1])
    for end in (19, 25):
        words = []
        for text in pair:
            bits = tuple(map(int, text))
            seed = realize((5, 13) + tuple(10+b for b in bits) + (end,))
            word = tuple(labels(seed))
            assert all(e == (0, 0, 1, 1, 0, 10+b, 1)
                       for b, e in zip(bits, word[2:-1]))
            words.append(word)
            mid = add(seed)
            last = add(mid)
            q = tuple(2+2*b for b in bits)
            assert folded(mid) == (11, 7) + q + ((19 if end == 19 else 21),)
            inner = tuple(x+y for x, y in zip(q, q[1:]))
            tail = (20+q[-1],) if end == 19 else (q[-1]+2, 19)
            assert folded(last) == (2, 9, 7+q[0]) + inner + tail
            assert not free(seed) and not free(mid)
            assert free(last) == (bits[0] == 0)
        compare(*words, k)


def seeds():
    pairs = [
        ('0', '1'),
        ('01', '10'),
        ('0110', '1001'),
        ('0110001', '1000110'),
        ('011000100110', '100010110001'),
        ('0110000011100001', '1000011100000110'),
    ]
    u, v = pairs[-1]
    assert u[:2] == u[-2:]
    pairs.append((u[:-2] + v, v + u[2:]))
    return pairs


def lengths(limit, pairs, templates):
    """Bound for a first difference of degree k+1, indexed by k."""
    n = [len(u) for u, v in pairs]
    for k in range(len(n), limit+1):
        n.append(min(n[k-r]*len(a) for r, a in templates.items() if 2*r <= k+1))
    return n


def verify():
    templates = {len(e): template(e) for e in EXPONENTS}
    pairs = seeds()
    for k, pair in enumerate(pairs):
        check_lift(pair, k)
    # Check the exact-order substitution at r=h and both parity choices.
    check_lift(substitute(pairs[3], templates[4]), 7)
    # Test both choices of the common block, including a zero coefficient.
    for h in (1, 2, 3, 4):
        a = templates[h+2]
        check_lift(switched(pairs[h-1], a), 2*h)
    n = lengths(64, pairs, templates)
    print("Checked the two decimal lifts and the orders of all seed pairs.")
    print("Binary length bounds from exact-order substitutions")
    print({k: n[k] for k in (1, 2, 3, 4, 5, 6, 8, 10, 12, 16, 20, 32, 64)})


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for the exact checks")
    verify()
