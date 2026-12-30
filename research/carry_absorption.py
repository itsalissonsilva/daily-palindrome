"""Decimal absorption and two constructive boundary probes. No pattern search."""
from .alternating_center import column_step
from .exceptional_dynamics import codes, step
from .mixed_seam import CYCLE, cap, center, digits, frame, renewal
from .seam_linear import TILE
from .self_similar_interior import complement, ring_pair, wrap

STANDARD = [3, 13, 0, 13, 3]
ORDINARY = [7, 14, 8, 14, 7]
MIXED = [7, 9, 18, 9, 7]
EDGE = [17, 8, 17, 18, 1, 0, 4, 3, 0]
SWITCH = [0, 1, 1, 1, 7]


def invert_growth(q):
    """Unique candidate for U. Decimal realizability is a separate condition."""
    u = []
    prev = 0
    for x in q[:-1]:
        v = x-prev
        if not -1 <= v <= 10:
            raise ValueError("code range")
        prev = 9-v if v in (-1, 10) else v
        u.append(prev)
    if not u or q[-1] != prev:
        raise ValueError("final join")
    return u


def code_return(a, frames=24):
    """Return an exact witness eight frames later if a code return succeeds."""
    if frames <= 0 or frames % 24:
        raise ValueError("whole periods required")
    x = a
    for t in range(frames):
        x = cap(x, t)
        if t == 7:
            witness = x
    target = a+TILE*(frames//12)
    if x[-1] >= 9 or codes(wrap(x, center(0)))[0] != codes(wrap(target, center(0)))[0]:
        return None
    assert renewal(witness, frames)
    return witness


def phase(t):
    p = TILE
    for _ in range(t % 48):
        p = ring_pair(p)[1]
    return p


def boundary_seed(extra=0):
    """At phase 11 join the physical edge to the actual 12-period wave."""
    if extra < 0:
        raise ValueError("negative copies")
    w = phase(11)
    return wrap(EDGE, w*extra+w[:6])


def birth_seed():
    """Solve the preceding joins from the center toward the outer 17."""
    a = [17, 13, 14, 6, 3, 4, 3, 6, 1, 6, 8, 5, 4]
    return a+a[::-1]


def restore(row):
    """At phase 13 exchange the two complementary representatives."""
    p = row[:]
    for j, x in ((8, 15), (9, 6)):
        p[j] = p[-1-j] = x
    return p


def central(row, width):
    if width > len(row) or (len(row)-width) % 2:
        raise ValueError("central width")
    j = (len(row)-width)//2
    return row[j:j+width]


def replay(p, pairs):
    """Check every mirror sum against independent decimal integer addition."""
    n = int(digits(p))
    states = [p]
    for _ in range(2*pairs):
        old = len(str(n))
        n += int(str(n)[::-1])
        s = str(n)
        p = column_step(p)
        assert len(s) == old + (len(states) % 2)
        assert s != s[::-1]
        assert p == [int(x)+int(y) for x, y in zip(s, s[::-1])]
        states.append(p)
    return states


def physical_pulse(extra=0):
    states = replay(boundary_seed(extra), 5)
    r = len(EDGE)
    for t in range(11, 16):
        p = states[2*(t-11)]
        ref = phase(t)
        mismatch = [j-r for j in range(r+3) if p[j] != ref[(j-r) % 12]]
        assert max(mismatch) == (-2, -1, 0, -2, -1)[t-11]
    lift = states[4]
    ref = restore(lift)
    assert lift[8:11] == [6, 15, 12]
    assert ref[8:11] == [15, 6, 12]
    assert codes(lift)[:2] == codes(ref)[:2]
    assert states[5] == column_step(ref)
    assert step(states[2]).q[9] == 17
    assert states[6][9:15] == phase(14)[:6]
    assert states[10][9] != phase(16)[0]
    return states


def born_pulse():
    states = replay(birth_seed(), 5)
    assert central(states[1], 7) == [14, 13, 9, 8, 9, 13, 14]
    assert central(states[2], 7) == [9]+MIXED+[9]
    assert central(states[4], 6) == [15, 15, 17, 17, 15, 15]
    assert central(states[6], 7) == center(7)
    assert central(states[10], 7) == center(0)
    j = (len(states[2])-5)//2
    for c in (STANDARD, ORDINARY):
        p = wrap(states[2][:j], c)
        q = column_step(column_step(p))
        assert q != states[4]
        assert codes(q)[:2] == codes(states[4])[:2]
        assert column_step(q) == states[5]
    return states


def asymmetric_pulse():
    """The two closing 9s transmit. The exceptional input is off center."""
    a = [17, 8, 8, 1, 5, 0, 18, 4, 9, 18, 5, 8, 1, 4, 2, 8, 3]
    states = replay(a+a[::-1], 5)
    assert codes(states[0])[0][6:12] == [9, 4, -1, 9, 5, 8]
    assert states[1][6:13] == [9, 13, 14, 8, 14, 13, 9]
    assert states[2][5:14] == [11, 9]+MIXED+[9, 11]
    assert states[4][7:13] == [15, 15, 17, 17, 15, 15]
    assert states[5][7:14] == [9, 12, 14, 16, 14, 12, 9]
    assert states[6][7:14] == center(7)
    assert states[10][8:15] != center(0)
    reference = states[2][:]
    reference[7:12] = reference[-12:-7] = STANDARD
    b = column_step(column_step(reference))
    assert b[7:13] == [6, 15, 8, 8, 15, 6]
    assert codes(b)[0] == codes(states[4])[0]
    assert column_step(b) == states[5]
    return states


def paired_seed(choices):
    """Independent phase-5 insertions. Both ends face a standard block."""
    c5 = CYCLE[5][0]
    a = [17, 6, 11, 4, 7, 2, 12, 11, 9]+complement(c5)
    for active in choices:
        c = SWITCH if active else c5
        a += [9]+c+[9]+complement(c[::-1])
    return wrap(a, center(5))


def paired_pulse(choices=(True,)):
    p = paired_seed(choices)
    q = paired_seed([False]*len(choices))
    a, b = replay(p, 4), replay(q, 4)
    assert codes(a[6])[0] == codes(b[6])[0]
    assert a[7:] == b[7:]
    for i, active in enumerate(choices):
        if active:
            j = 15+12*i
            assert a[3][j:j+7] == [9, 3, 7, 8, 12, 13, 9]
            assert a[4][j:j+7] == [9, 7, 14, 17, 5, 7, 9]
            assert a[6][j+1:j+7] == [15, 6, 8, 8, 6, 15]
    def integer(row):
        n = int(digits(row))
        for _ in range(8):
            n += int(str(n)[::-1])
        return n
    assert integer(p) == integer(q)
    return a


if __name__ == "__main__":
    for c in (STANDARD, ORDINARY, MIXED):
        print(c, frame(c))
    for name, states in (("edge", physical_pulse()), ("birth", born_pulse()),
                         ("asymmetric", asymmetric_pulse()), ("paired", paired_pulse())):
        print(name, digits(states[0]))
        for t, p in enumerate(states[::2]):
            print("pair", t, p[:len(p)//2+1])
