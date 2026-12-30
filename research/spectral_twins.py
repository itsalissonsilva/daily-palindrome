"""A same-width collision in two successive exact spectral energy observations.

Run python -B -m research.spectral_twins. No solver or floating point needed.
"""
from research.first_depth import step, row, realize


def comparison():
    # Outside to center. Constant runs are separated by three zero sums.
    half = (12, 0, 0, 1, 18, 0, 0, 0, 0)
    blocks = [
        (0,)*3, (1,)*13, (2,)*8, (4,)+(5,)*3+(4,),
        (3,)+(6,)*129+(3,), (9,)*6+(10,), (10,)*5, (11,)*3,
        (4,)+(14,)*201+(4,), (3,)+(15,)*5+(3,), (1, 1), (9, 12)
    ]
    half += sum((b+(0,)*3 for b in blocks), ()) + (0,)*3 + (11,)*4
    if len(half) != 441:
        raise ArithmeticError("width")
    p = half+half[::-1]
    n = realize(p)
    # Moving a unit across a reflected pair of sum 1 changes the residue
    # by plus or minus 2 modulo 11 and by 0 modulo 9.
    for delta in range(11):
        m = n
        positions = [i for i, u in enumerate(half) if u == 1
                     and i % 2 == (0 if delta <= 5 else 1)]
        for j in positions[:min(delta, 11-delta)]:
            m += 10**j-10**(881-j)
        if m % 99 == 11 and row(m) == p:
            return m
    raise ArithmeticError("split")


def metrics(n):
    p = row(n)
    return (len(p), n % 99, p[0], sum(p), sum(u*u for u in p), max(p),
            str(n) == str(n)[::-1])


def matching_prefix(half_width=441):
    """Second control. Same first four sums, but fails in the following block."""
    if half_width < 23:
        raise ValueError("leave room around the isolated 5")
    half = (12, 11, 9, 2, 8)+(0,)*8+(5,)+(0,)*(half_width-14)
    p = half+half[::-1]
    n = realize(p)
    n += 3*(1-10**(2*half_width-1))+2*(100-10**(2*half_width-3))
    if n % 99 != 11 or row(n) != p:
        raise ArithmeticError("prefix split")
    return n


def check_prefix():
    real, other = 196, matching_prefix()
    for _ in range(2115):
        real = step(real)
    for k in range(6):
        a, b = metrics(real), metrics(other)
        if k < 4 and (row(real)[:4] != row(other)[:4] or a[:2] != b[:2]):
            raise ArithmeticError(("prefix", k))
        if a[-1] or b[-1] != (k == 5) or (b[5] < 10) != (k == 4):
            raise ArithmeticError(("prefix escape", k))
        real, other = step(real), step(other)


def check():
    real, other = 196, comparison()
    for _ in range(2115):
        real = step(real)
    rows = []
    for k in range(5):
        a, b = metrics(real), metrics(other)
        if k < 2 and a[:5] != b[:5]:
            raise ArithmeticError(("moments", k))
        if k <= 2 and a[:3] != b[:3]:
            raise ArithmeticError(("outer", k))
        if a[:2] != b[:2] or a[-1] or b[-1] != (k == 3):
            raise ArithmeticError(("trajectory", k))
        if k < 4 and (a[5] < 10 or (b[5] < 10) != (k == 2)):
            raise ArithmeticError(("carry", k))
        rows.append((2115+k, a, b))
        real, other = step(real), step(other)
    return rows


if __name__ == "__main__":
    check_prefix()
    print("step, real and alternative (width, residue mod 99, outer, S, Q, max, palindrome)")
    for record in check():
        print(*record)
