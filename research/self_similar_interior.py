"""Direct interior dynamics. No solver or search required."""
from .alternating_center import emit, paired
from .regeneration_ancestry import B, TARGET, handoff, block

TILE = (4, 10, 10)
MIXED = ((1, 17, 17, 1), (6, 9, 12, 9), (13, 13, 5, 5), (9, 18, 9, 0))


def ring_pair(word):
    """True cyclic growth and stay with independent carry directions."""
    def outgoing(a, direction):
        if all(x == 9 for x in a):
            raise ValueError("carry needs an external boundary")
        # One circuit fixes the input since the ring contains a reset.
        order = range(len(a)) if direction == 1 else reversed(range(len(a)))
        order = list(order)
        out = [0] * len(a)
        c = 0
        for j in order + order:
            c = (a[j] + c) // 10
            out[j] = c
        return out

    f, b = outgoing(word, 1), outgoing(word, -1)
    u = [x+l-10*r for x, l, r in zip(word, f, b)]
    v = [x+r-10*l for x, l, r in zip(word, f, b)]
    q = [u[j-1]+a for j, a in enumerate(v)]
    f, b = outgoing(q, 1), outgoing(q, -1)
    return q, [2*x+f[j-1]+b[(j+1) % len(q)]-10*(f[j]+b[j])
               for j, x in enumerate(q)]


def complement(word):
    return [18 - x for x in word]


def wrap(prefix, core):
    return prefix + core + prefix[::-1]


def interior_step(x, t, phase):
    """Return the length +1 interior and the inward stay bit."""
    if t not in (0, 1) or phase not in range(4):
        raise ValueError((t, phase))
    edge = (t, 13 + 2*t, 11 + 4*t, 3 + 9*t)[phase]
    digits, end = emit(x, edge // 10)
    q = paired(digits + [edge % 10 + end])
    out, bit = emit(q, int(phase == 3))
    return paired(out), bit


def renew(t, x):
    """One successful block returns (next bit, enlarged interior)."""
    for phase, required in enumerate((0, 1, t, None)):
        x, bit = interior_step(x, t, phase)
        if required is not None and bit != required:
            return None
    return bit, x


def tiled(length, phase, high=False):
    """A left-to-right slice. 2*phase+length-1 divisible by 3 gives symmetry."""
    a = [TILE[(j+phase) % 3] for j in range(length)]
    return complement(a) if high else a


def periodic_pair(word, high=False):
    """One pair on a periodic bulk in fixed exterior coordinates."""
    code = [a-9 if a > 9 else a for a in word]
    if 9 in word:
        raise ValueError("mixed growth carries require their two boundary bits")
    q = [code[j-1] + v for j, v in enumerate(code)]
    if not all(0 <= a + int(high) - 10*int(high) <= 9 for a in q):
        raise ValueError("nonuniform stay carries")
    return [2*a - 18*int(high) for a in q]


def check():
    for i, tile in enumerate(MIXED):
        q, nxt = ring_pair(tile)
        assert tuple(nxt) == MIXED[(i+1) % 4]
        print(tile, q, nxt)
    for high in (False, True):
        a = tiled(3, 0, high)
        for step in range(1, 4):
            a = periodic_pair(a, high)
            assert a == tiled(3, step, high)
        # Nine blocks add 18 entries to each half. Three add six.
        increment = 2 * sum(a)
        print("tile", a, "digit sum added per three blocks mod 9", increment % 9)
        assert increment % 9 != 0 and 3*increment % 9 == 0
    c = TARGET
    for j in range(7):
        t, d, e, h, last, _ = handoff(c)
        got = renew(t, c[4:-4])
        if j < 6:
            assert (d, e, h) == (0, 1, t)
            assert got == (last, block(c)[4:-4])
            c = wrap(B[:3] + [last], got[1])
        else:
            assert got is None
    print("Exact interior renewal on the known center stops at block seven.")


if __name__ == "__main__":
    check()
