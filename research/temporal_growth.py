"""Exact local identities for endpoint rank lower bounds in bases 10 and 16."""

LONG = (14, 11, 3, 8, 5, 16, 0, 9)
IMAGE = (4, 7, 5, 11, 13, 12, 7, 10)
STEM = 'HDE5E436ACH'
REPEAT = '388205HB51BGG8H366624EHC3206640239H39D20A5FADA3H'


def scan(word, carry, base):
    digits = []
    for x in word:
        carry, digit = divmod(x+carry, base)
        digits.append(digit)
    return tuple(digits), carry


def strip(word, low, high, pending, base):
    """Prescribe the bit from each end and the pending digit for growth."""
    left, next_low = scan(word, low, base)
    right, next_high = scan(word[::-1], high, base)
    right = right[::-1]
    emitted = right if pending is None else (pending,) + right[:-1]
    return tuple(x+y for x, y in zip(left, emitted)), next_low, next_high, right[-1]


def tiles(base, long, image):
    single = (base-1,)
    for p, q in [(long, image), (single, single)]:
        assert p[-1] == base-1
        assert strip(p, 0, 1, 0, base) == (q, 0, 1, 0)
        out, f, b, _ = strip(q, 1, 0, None, base)
        assert (out, f, b) == (single + p[:-1], 1, 0)
    assert any(x != base-1 for x in long)
    assert any(x != base-1 for x in image)
    assert long[0] != base-1 and image[0] != base-1


def exterior(base, period, stem, repeat):
    """Check each phase using one stem and one repeat."""
    a, b = stem, repeat
    for t in range(period):
        g = int(t % 2 == 0)
        assert a[0] == (2*base-3 if g else base-2)
        assert max(a) >= base and any(x != base-1 for x in b)
        _, reverse = scan(b[::-1], 0, base)
        next_a, f, out, h = strip(a, 0, reverse, 1 if g else None, base)
        next_b, ff, bb, hh = strip(b, f, reverse, h if g else None, base)
        assert out == g and ff == f and bb == reverse
        if g:
            assert hh == h
        a, b = next_a, next_b
    assert (a, b) == (stem, repeat)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    a10 = tuple(int(x, 19) for x in STEM)
    b10 = tuple(int(x, 19) for x in REPEAT)
    assert len(a10) == 11 and len(b10) == 48
    tiles(10, LONG, IMAGE)
    exterior(10, 8, a10, b10)
    print("Both decimal tiles and all eight exterior phases verified.")
    tiles(16, (23, 3, 14, 8, 11, 25, 17, 6, 28, 0, 15),
          (7, 11, 17, 22, 19, 21, 12, 8, 19, 13, 16))
    exterior(16, 4, (29, 13, 8, 1), (15, 19, 10, 28, 23, 1))
    print("Both base-16 tiles and all four exterior phases verified.")
