"""Replay the paired checkpoint obstruction for cuts of up to six widths."""
from .closure_control_196 import CONTROL, iterate
from .exceptional_dynamics import scan
from .first_depth import realize, row, step
from .two_ended import history
from .width_return import block


def control():
    p = row(iterate(CONTROL, 279))
    band = (12,) * 774
    return realize(p[:46] + band + p[46:-46] + band + p[-46:])


# The final symbol is the doubled center. The preceding symbols are mirror
# sums in order, one base-19 digit per pair. Arithmetic replay is sufficient.
ALTERNATIVE = (
    "c70951d6b2c572b948459760945163636214229g62823648859h6c90144f95759f42068i969g"
    "3749ad95c9391939a09ic994273749ad95c9391939a09ic994273749ad95c9391939a09ic994"
    "273749ad95c9391939a09ic994273749ad95c9391939a09ic994273749ad95c9391939a09ic9"
    "94273749ad95c9391939a09ic994273749ad95c9391939a09ic994273749ad95c9391939a09i"
    "c994273749ad95c9391939a09ic994273749ad95c9391939a09ic994273749ad95c9391939a0"
    "9ic994273749ad95c9391939a09ic994273749ad95c9391939a09ic994273749ad95c9391939"
    "a09ic994273749ad95c9391939a09ic994273749ad95c9391939a09ic994273749ad95c93919"
    "39a09ic994273749ad95c9391939a09ic994273749ad95c9391939a09ic994273749ad95c939"
    "1939a09ic994273749ad95c9391939a09ic994273749ad95c9391939a09ic994273749ad95c9"
    "391939a09ic994273749ad95c9391939a09ic994273749ad95c9391939a09ic994273749ad95"
    "c9391939a09ic994273749ad95c9391939a09ic94737246i969i642739965929572129f691d9"
    "6"
)


def alternative():
    a = tuple(int(s, 19) for s in ALTERNATIVE)
    return realize(a + a[-2::-1])


def checkpoints(n, first, last):
    result = []
    for t in range(first, last + 1):
        y = step(n)
        if len(str(y)) > len(str(n)):
            result.append((t, n, row(n)))
        n = y
    return result


def label(point):
    _, n, p = point
    carries = scan(p, 0)
    _, masks = block(n)
    return (len(p), n % 99, p[0], p[1] % 9, len(masks),
            carries == carries[::-1], not all(masks))


def paired(p, q):
    """Compare aligned pairs in the shorter, left half, omitting its center."""
    assert len(p) < len(q)
    order, complement2, complement3, high, parity, diff9, sum9 = (set() for _ in range(7))
    chunks = seen = 0
    for i, x in enumerate(p[:len(p)//2]):
        y = q[i]
        # Close a chunk once both truth values of the comparison appear.
        seen |= 1 << (x > y)
        if seen == 3:
            chunks += 1
            seen = 0
        order.add((i % 2, (x > y) - (x < y)))
        sign = (x+y > 18) - (x+y < 18)
        complement2.add((i % 2, sign))
        complement3.add((i % 3, sign))
        high.add((x >= 10, y >= 10))
        parity.add((x % 2, y % 2))
        diff9.add((x-y) % 9)
        sum9.add((x+y) % 9)
    return (order, complement2, complement3, high, parity, diff9, sum9), chunks


def compare(p, q, r, s):
    features, first = paired(p, q)
    other, second = paired(r, s)
    assert features == other
    # Every binary word of length at most this bound occurs as a subsequence.
    return min(first, second)


def check():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    a = checkpoints(iterate(196, 2115), 2115, 4022)
    alt = checkpoints(alternative(), 0, 18)[::-1]
    primary = checkpoints(history(774)[0], 0, 27)[::-1]
    # Use the first history for suffixes of one through four checkpoints.
    # Both histories end at exactly the same integer. Each right cut has to
    # include every predecessor, even when different cuts use different ones.
    u = [(t-9, n, p) for t, n, p in primary[:5]] + alt[5:]
    assert primary[0][1] == alt[0][1]
    assert [len(p) for _, _, p in a] == list(range(882, 1680))
    assert [t for t, _, _ in a[-7:]] == [4004, 4007, 4009, 4013, 4014, 4018, 4022]
    assert [t for t, _, _ in u] == [18, 14, 10, 9, 5, 3, 0]
    assert u[0][1] == iterate(control(), 12)
    assert row(iterate(alternative(), 6)) != row(control())
    assert label(a[-1]) == (1679, 55, 17, 0, 1, False, False)
    assert label(u[0]) == (1679, 55, 17, 0, 1, True, True)
    hit = iterate(u[0][1], 2)
    assert str(hit) == str(hit)[::-1]

    # U_0 is always kept on the left swaps. Neither swap compares it to A_797.
    n = len(a) - 1
    left = right = 0
    bounds = []
    for j in range(1, 7):
        t, _, v = a[n-j]
        s, _, z = u[j]
        common = label(u[j])
        assert common == label(a[n-j]) and not common[-1]
        assert a[n][0] - t == u[0][0] - s
        bounds.append(compare(v, u[0][2], z, u[0][2]))
        left += 1
        for i in range(n-j):
            x = a[i][2]
            bounds.append(compare(x, z, x, v))
            right += 1
        print("Matched at time", t, "and control offset", s, common)
    assert (left, right) == (6, 4761)
    assert len(bounds) == 4767 and min(bounds) == 21
    print("Minimum number of complete binary chunks", min(bounds))
    return left, right


if __name__ == "__main__":
    print("Left and right swaps", check())
