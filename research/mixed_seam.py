"""A five-position center with two recurrent mixed seams.

All rows are mirror sums, units first. One frame is G,S,G,S.
"""
from .exceptional_dynamics import codes, scan, stay
from .self_similar_interior import complement, wrap
from .alternating_center import Exterior, column_step

C0 = [11, 14, 12, 14, 11]


def on_opposite_sides(p):
    """Stay between opposite-sign neighbors at each end."""
    return stay(p, int(p[0] < 9), int(p[-1] < 9))[0]


def internal(p):
    u, v, _ = codes(p)
    return [x+y for x, y in zip(u, v[1:])]


def exposed(x):
    if x == 9:
        raise ValueError("missing reset")
    return x+10 if x < 9 else x-10


def frame(c):
    """Four center rows and the next center. Each cut lies between resets."""
    if c[::-1] != c or c[0] == 9:
        raise ValueError("center geometry")
    end = exposed(c[0])
    q = [end]+internal(c)+[end]
    b = on_opposite_sides(q)
    z = internal(b)
    if b[0] == 9 or z[0] == 9:
        raise ValueError("middle or closing reset missing")
    return q, b, z, on_opposite_sides(z)


def orbit():
    rows = []
    c = C0
    for t in range(8):
        q, b, z, nxt = frame(c)
        rows.append((c, q, b, z))
        c = nxt
    assert c == C0
    assert all(complement(a) == b for u, v in zip(rows[:4], rows[4:])
               for a, b in zip(u, v))
    return rows


CYCLE = orbit()


def requirement(t):
    c, _, b, z = CYCLE[t % 8]
    return int(c[0] < 9), 9-(b[0]-9*int(b[0] > 9)), int(z[0] < 9)


def cap(a, t):
    """One exact step on a physical prefix, discarding both center and reflection."""
    h, target, bit = requirement(t)
    if a[0] != 17 or a[-1] == 9 or int(a[-1] > 9) != h:
        raise ValueError("initial edge or polarity")
    q = [8]+internal(a)+[exposed(a[-1])]
    b = stay(q, 0, h)[0]
    if b[0] != 17:
        raise ValueError("second growth edge")
    mid = CYCLE[t % 8][2][0]
    u, v, _ = codes(b, 0, int(mid > 9))
    if u[-1] != target:
        raise ValueError("central sum")
    z = [8]+[x+y for x, y in zip(u, v[1:])]
    if scan(z, 0)[-1] != bit:
        raise ValueError("mixed stay")
    nxt = stay(z, 0, 1-bit)[0]
    if nxt[0] != 17:
        raise ValueError("closing edge")
    assert (sum(nxt)-16*sum(a)-4*(1-2*h)-1+2*(bit+target)) % 9 == 0
    return nxt


def center(t):
    return [9]+CYCLE[t % 8][0]+[9]


def finite_prefix(k=1):
    """Supports at least 20*k frames including the center and both seams."""
    if k < 1:
        raise ValueError("positive scale")
    ex = Exterior(2)
    a = (ex.A[0]+ex.B[0]*k)[:-1]
    for j in range(20*k+1, 0, -1):
        if j < 20*k+1:
            a += [9]
        a += complement(C0) if j % 2 else C0
    return a


def digits(p):
    if p != p[::-1] or (len(p) % 2 and p[len(p)//2] % 2):
        raise ValueError("mirror sums")
    return ''.join(str((x+int(2*j < len(p)-1))//2) for j, x in enumerate(p))


def replay(k=1, as_integer=False):
    a = finite_prefix(k)
    p = wrap(a, center(0))
    seed = digits(p)
    n = int(seed) if as_integer else None
    for t in range(20*k):
        a = cap(a, t)
        for _ in range(4):
            p = column_step(p)
            if as_integer:
                n += int(str(n)[::-1])
                s = str(n)
                assert s != s[::-1]
                assert [int(x)+int(y) for x, y in zip(s, s[::-1])] == p
        assert p == wrap(a, center(t+1))
    return seed



def ports(a, t):
    """Normalized (terminal sum, preceding growth code, two stay inputs).

    The second stay input is computed to the left of the new seam.
    This probe does not call cap or require that the step succeeds.
    """
    flip = int(t % 8 >= 4)
    if len(a) < 2 or a[0] != 17 or a[-1] == 9:
        raise ValueError("prefix")
    u, _, _ = codes(a)
    q = [8]+internal(a)+[exposed(a[-1])]
    b, f, _ = stay(q, 0, flip)
    v, s, _ = codes(b, 0, int(CYCLE[t % 8][2][0] > 9))
    z = [8]+[x+y for x, y in zip(v, s[1:])]
    g = scan(z, 0)
    return (18-a[-1] if flip else a[-1], 9-u[-2] if flip else u[-2],
            f[-3] ^ flip, g[-2] ^ flip)


def port_law(values, t):
    x, u, l, m = values
    j = t % 4
    if m != int(j == 2):
        return False
    if j == 1:
        return x == 0 and u-4*l in (0, 1)
    if j == 3:
        return x == 5 and l == 0 and u in (1, 2)
    d = j//2
    return ((x == 3 and l == 0 and u == 3+d) or
            (x == 7 and u == 9+d-5*l))


def renewal(a, frames=24):
    """Sufficient finite certificate for a bounded join to this wave.

    The cut after the original prefix is fixed in exterior coordinates.
    Check a full period plus one inserted block. The math note proves
    independence from further insertions.
    """
    if frames <= 0 or frames % 24:
        raise ValueError("use whole 24-frame blocks")
    block = [9]+C0+[9]+complement(C0)
    def check(start):
        x = start
        for t in range(frames):
            x = cap(x, t)
        return x
    return (check(a) == a+block*(frames//12) and
            check(a+block) == a+block*(frames//12+1))


if __name__ == "__main__":
    for i, rows in enumerate(CYCLE):
        print(i, requirement(i), rows)
    seed = replay(as_integer=True)
    print("Width", len(seed), "verified additions", 80)
    print(seed)
