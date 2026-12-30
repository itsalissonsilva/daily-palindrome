"""Integer verification of two obstructions to a tensor witness for 196.

Run python -B -m research.singular_certificate from the project root.
The checks depend only on decimal arithmetic and the table below.
"""
from collections import Counter
from fractions import Fraction
from itertools import product


# Each line gives the seed and its positive integer multiplicity.
BALANCE = """33 746
76 281
191 295
292 85
303 36
313 174
333 545
343 4
392 201
393 558
404 281
483 1317
493 571
544 277
685 183
786 192
867 1317
887 290
3433 574
3443 9
4553 174
4653 545
4773 313
8107 174
8217 545
8547 317
12920 183
12921 183
20902 27
21902 27
45943 1192
58874 183
64835 9
68885 18
85847 1192
86857 9
87867 174
98879 98
335433 869
547734 4
2029202 50
2519052 209
2619052 18
5378625 183
6458435 85
7778676 85
8778677 85
33554433 597
203090302 24
263090262 10
278190762 8
378493762 9
20442913302 18
26440903362 9
27761906762 10
27771906762 22
37743933762 76
54884937734 9
86466855367 9
2044409033302 42
2624409033262 5
3774329133762 9
5493439333834 85
204444090333302 67
277244090332762 5
2776724409033275762 16
20447672430903327563302 8
21447672430903327563312 2
21447672440903327563312 16
277657667244090332755745762 15
277657667667244090332755755745762 2
27765766727672440903327562755745762 15
2776576672767524409033247562755745762 9
277657667243757244090332746332755745762 22"""


def add(x):
    return x + int(str(x)[::-1])


def row(x):
    digits = list(map(int, str(x)))
    return tuple(a + b for a, b in zip(digits, reversed(digits)))


def free(x):
    return max(row(x)) < 10


def observable(x):
    value = Fraction(1)
    for _ in range(3):
        carry = count = 0
        for s in row(x):
            carry = (s + carry) // 10
            count += carry
        value *= 1 - Fraction(1, 2**count)
        x = add(x)
    return value


def labels(x):
    """Read the unique path from the ordinary sum without any inverse search."""
    p = row(x)
    w = len(p)
    y = list(map(int, str(add(x))[::-1]))
    c = [0]
    for i, s in enumerate(p):
        bit, digit = divmod(s + c[-1], 10)
        c.append(bit)
        assert digit == y[i]
    growth = c[-1]
    assert len(y) == w + growth
    if growth:
        assert y[-1] == 1
    m = w//2
    for i in range(m+1):
        left = c[i]
        right = c[w-i]
        pending = y[w-i] if growth else 0
        if i == m:
            if w % 2:
                assert p[m] % 2 == 0
                symbol = 20 + p[m]//2
            else:
                assert left == right
                symbol = 19
            high_in = 2
        else:
            symbol = p[i]
            high_in = c[w-1-i]
        yield (int(i == 0), growth, left, right, pending, symbol, high_in)


def check_balance():
    seeds = [tuple(map(int, s.split())) for s in BALANCE.splitlines()]
    assert len(seeds) == len({x for x, n in seeds}) == 74
    assert sum(n for x, n in seeds) == 16006
    assert max(len(str(x)) for x, n in seeds) == 39
    lhs, rhs = Counter(), Counter()
    for x, n in seeds:
        assert x > 0 and n > 0
        for symbol in labels(x):
            lhs[symbol] += n
        if not free(x):
            for symbol in labels(add(x)):
                rhs[symbol] += n
    for symbol in labels(196):
        rhs[symbol] += 4112
    assert lhs == rhs
    print('Balanced', len(lhs), 'labels over', sum(lhs.values()), 'weighted input events')


def check_cube():
    n = 196
    for _ in range(4):
        n = add(n)
        assert str(n) != str(n)[::-1]
    assert n == 13783
    first_free = {}
    seen = {}
    difference = Fraction(0)
    for a, b, c in product((1,4), (12,11), (10,14)):
        # Fixed leading digits 1,9 and a legal split on the low side.
        x = 10000 + 9000 + 100*(c//2) + 10*(b-9) + (a-1)
        difference += (-1)**((a == 1) + (b == 12) + (c == 10))*observable(x)
        assert row(x) == (a,b,c,b,a)
        f = tuple(labels(x))
        assert len(f) == 3 and all(t[1] == 0 for t in f)
        for i, value in enumerate((a,b,c)):
            assert seen.setdefault((i,value), f[i]) == f[i]
        if (a,b,c) == (4,11,14):
            assert row(x) == row(n)
            continue
        for k in range(6):
            if free(x):
                first_free[a,b,c] = k
                break
            x = add(x)
    assert first_free == {
        (1,12,10): 1, (1,12,14): 4, (1,11,10): 1, (1,11,14): 2,
        (4,12,10): 1, (4,12,14): 5, (4,11,10): 1,
    }
    print('First free times on the seven other corners', first_free)
    assert difference == Fraction(63, 256)
    assert observable(196) == observable(13783) == Fraction(21, 64)
    assert observable(33520) > 0 and observable(add(33520)) == 0
    print('Mixed difference', difference, 'and initial value', observable(196))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable Python assertions for certificate verification')
    check_cube()
    check_balance()
