"""Small exact certificates for the width estimates in RADIX_THRESHOLDS.md."""
from collections import Counter

from research.radix_nonclosure import add, digits, events, row, value
from research.short_signatures import EXPONENTS, compare, seeds, switched, template


def integer(base, half, center=None):
    left = tuple((x+1)//2 for x in half)
    right = tuple(x//2 for x in reversed(half))
    mid = () if center is None else (center,)
    assert left[0] and all(0 <= x < base for x in left + mid + right)
    n = value(left + mid + right, base)
    assert row(n, base) == half + tuple(2*c for c in mid) + half[::-1]
    return n


def orient(pair):
    """Cancel the common prefix, restore length and make 1 the rarer bit."""
    a, b = pair
    assert a != b and len(a) == len(b) and Counter(a) == Counter(b)
    offset = next(i for i in range(len(a)) if a[i] != b[i])
    a, b = (x[offset:] + '0'*offset for x in (a, b))
    if 2*a.count('1') > len(a):
        a, b = (x.translate(str.maketrans('01', '10')) for x in (a, b))
    return (a, b) if a[0] == '0' else (b, a)


def overhead(base, odd, guard=False):
    if base == 2:
        return (2 if odd else 5) + 3*int(guard)
    return 2


def lift(base, bits, odd, pad=0, guard=False):
    """The direct lift at b >= 4 and the two lifts with separated ones."""
    assert base >= 2 and pad >= 0
    center = base//2 if odd else None
    z = tuple(map(int, bits.replace('1', '10') if base < 4 else bits))
    z += (0,)*pad
    if base == 2:
        prefix = (1, 0, 0, 1) if guard else (1,)
        suffix = (0,) if odd else (0, 2, 0, 0)
        half = prefix + z + suffix
    elif base % 2:
        prefix = (base//2, base+(base-3)//2)
        half = prefix + tuple(base-1+x for x in z)
    else:
        prefix = (base//2, base+base//2-1)
        half = prefix + tuple(base-1+(1-x)*(base//2) for x in z)
    assert len(half) == len(z) + overhead(base, odd, guard)
    return integer(base, half, center)


def verify(base, pair, k, odd, guard=False, extra=0, pad_to_max=True):
    bits = orient(pair)
    size = len(bits[0])
    inserted = bits[0].count('1') if base < 4 else 0
    slots = 3*size//2 if base < 4 and pad_to_max else size+inserted
    pad = slots-size-inserted+extra
    initial = tuple(lift(base, w, odd, pad, guard) for w in bits)
    expected = 2*(overhead(base, odd, guard)+slots+extra)+odd
    words = tuple(tuple(events(x, base)) for x in initial)
    compare(*words, k)
    assert all(len(digits(x, base)) == expected for x in initial)
    hist = [Counter(events(add(x, base), base)) for x in initial]
    assert hist[0] != hist[1]
    for bit, x in enumerate(initial):
        for j in range(3):
            assert (max(row(x, base)) < base) == (j == 2 and bit == 0)
            y = add(x, base)
            d = digits(y, base)
            grow = j == 1 or (j == 2 and bit and base == 2 and not guard)
            assert len(d) == len(digits(x, base)) + int(grow)
            if base != 2 or guard:
                assert (d == d[::-1]) == (j == 2 and bit == 0)
            x = y
    return expected


def binary_even_reconstruction():
    a, b = (integer(2, w) for w in ((2, 1, 2, 2), (2, 2, 1, 2)))
    compare(tuple(events(a, 2)), tuple(events(b, 2)), 1)
    for k, pair in enumerate(seeds()[1:5], 1):
        start = [integer(2, (1, 0, 2) + tuple(1+int(x) for x in w)) for w in pair]
        assert all(max(row(x, 2)) >= 2 for x in start)
        compare(*(tuple(events(x, 2)) for x in start), k)


def main():
    if not __debug__:
        raise RuntimeError('Enable assertions for the exact comparisons')
    binary_even_reconstruction()
    examples = list(enumerate(seeds()[1:5], 1))
    examples.append((4, switched(seeds()[1], template(EXPONENTS[3]))))
    for base in (2, 3, 4, 5, 6, 7, 10, 17):
        for k, pair in examples:
            for odd in (False, True):
                verify(base, pair, k, odd)
                if base == 2:
                    verify(base, pair, k, odd, guard=True)
        verify(base, ('110110', '111001'), 2, True, extra=2)
        verify(base, ('011011', '100111'), 2, False)
        widths = tuple(verify(base, seeds()[5], 5, odd, pad_to_max=False)
                       for odd in (False, True))
        assert widths == {2: (54, 49), 3: (48, 49)}.get(base, (36, 37))
        print('Checked both parities through order five in base', base, widths)


if __name__ == '__main__':
    main()
