"""Exact return tests for the two twenty-column exteriors. No search."""
from .alternating_center import Exterior, center_pair, emit, paired
from .relay_regeneration import growth_code

B = Exterior(0).B[0]
TARGET = B[:14] + [14] + B[:14][::-1]


def middle(phase, core):
    """Actual growth middle Q, including its two endpoints."""
    digits, end = emit(core, phase)
    return paired(digits + [(1, 4)[phase] + end])


def inward(word, start):
    """Backwards carry leaving start, with a low sentinel at the far end."""
    return int(next((x for x in word[start:] if x != 9), 0) > 9)


def first_half(core):
    return center_pair(1, center_pair(0, core))


def returns(core):
    """One physical block replenishes its layer. Only two pairs and Q needed."""
    u = first_half(core)
    return u[9] == 4 and bool(inward(middle(0, u), 10))


def block(core):
    """Strip exactly one layer on success. Extra layers stay in the core."""
    w = first_half(first_half(core))
    return w[20:-20] if w[:20] == B else None


def handoff(core):
    """Read three carries and the fourth pair's growth middle, before its stay."""
    z = growth_code(0, core)
    if z[:3] != [7, 4, 6] or len(z) < 4 or z[3] not in (0, 1):
        raise ValueError("requires growth prefix 7460 or 7461")
    p = center_pair(0, core)
    u = center_pair(1, p)
    v = center_pair(0, u)
    d = inward(middle(0, core), 4)
    e = inward(middle(1, p), 9)
    h = inward(middle(0, u), 14)
    q = middle(1, v)
    return z[3], d, e, h, inward(q, 19), q


def next_bit(core):
    """Fourth code value after renewal, or None if the branch is lost."""
    t, d, e, h, last, q = handoff(core)
    a = 2 * ((8*t + 4*d + 2*e + h) % 9) + last
    if a in (4, 5, 14):
        return int(a != 4)
    if a in (3, 13):
        # W[23] is 9. Read the reflected growth carry from W[24:].
        # Only the suffix of the stay is needed. Q[18] = 9 or 14.
        low = int(a == 13)
        tail = q[19:] + [8]
        back = [0] * (len(tail) + 1)
        for j in reversed(range(len(tail))):
            back[j] = (tail[j] + back[j+1]) // 10
        # Stop at the middle. If all are 9, the reflected 15 resets high.
        for j, x in enumerate(tail[:(len(core) - 3)//2]):
            low, digit = divmod(x + low, 10)
            total = digit + (x + back[j+1]) % 10
            if total != 9:
                return 0 if total > 9 else None
        return 0
    return None


if __name__ == "__main__":
    core = TARGET
    for j in range(9):
        z = growth_code(0, core)
        u = first_half(core)
        print(j+1, z[:4], "U[9]", u[9], "carry", inward(middle(0, u), 10),
              "signals", handoff(core)[1:5] if z[:4] == [7, 4, 6, 0] else "-")
        following = block(core)
        assert returns(core) == (following is not None) == (j < 8)
        if following is None:
            break
        core = following
