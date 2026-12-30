"""Congruence collisions at width checkpoints. All digit arrays are units first."""
from collections import Counter
from math import gcd
from research.first_depth import step


def add(d):
    out, carries, c = [], [], 0
    for a, b in zip(d, reversed(d)):
        c, r = divmod(a+b+c, 10)
        out.append(r)
        carries.append(c)
    if c:
        out.append(c)
    return out, carries


def fold(seq, q, m):
    return tuple(sum(seq[r::q]) % m for r in range(q))


def profile(d, q, m):
    """Digit vector of the predecessor and its next three carry vectors."""
    data = [fold(d, q, m)]
    for _ in range(3):
        d, c = add(d)
        data.append(fold(c, q, m))
    return data


# For each isolated input block the three pairs list offsets of outgoing 1
# bits on the units side and on the reflected side, before, at and after G.
EMPTY = ((), ())
PAIR = ((0,), (0,))
TABLE = {
    (1,): (EMPTY, EMPTY, EMPTY),
    (10,): (PAIR, EMPTY, EMPTY),
    (5,): (EMPTY, PAIR, EMPTY),
    (15, 9, 5): (((0, 1), (0,)), ((0, 1, 2), (0, 1, 2)), EMPTY),
    (9, 11): (((1,), (0, 1)), EMPTY, ((0, 1), (0, 1))),
    (1, 13, 17, 6): (((1, 2), (1, 2)), ((2, 3), (2, 3)), ((1, 2, 3), (1, 2, 3))),
    (9, 10): (((1,), (0, 1)), EMPTY, ((0, 1), (0,))),
    (4, 15): (((1,), (1,)), ((1,), (0, 1)), PAIR),
}


def split(u):
    return min(9, u), max(0, u-9)


def verify_table():
    """Check the common exterior and every closest pair, for both centers."""
    for left in TABLE:
        for right in TABLE:
            for center in ([], [0]):
                d = [0]*33 + center + [0]*33
                d[0], d[-1], d[1], d[-2] = 2, 3, 7, 7
                blocks = ((12, left), (21, right))
                for start, block in blocks:
                    for j, u in enumerate(block, start):
                        d[j], d[-1-j] = split(u)
                for t in range(3):
                    d, c = add(d)
                    edge = ((1, len(c)-2), (0, len(c)-1), (1, 2, len(c)-2))[t]
                    expected = set(edge)
                    for start, block in blocks:
                        lo, hi = TABLE[block][t]
                        expected.update(start+i for i in lo)
                        expected.update(len(c)-1-start-i for i in hi)
                    if {i for i, bit in enumerate(c) if bit} != expected:
                        raise ArithmeticError((left, right, t))
                if max(a+b for a, b in zip(d, reversed(d))) > 9:
                    raise ArithmeticError("terminal", left, right)


def synthesize(w, q, m, target):
    """Make a real S,G,S path with arbitrary prescribed profiles, then a palindrome."""
    if q < 1 or m < 2 or len(target) != 4 or any(len(v) != q for v in target):
        raise ValueError((w, q, m))
    residual = [list(a) for a in target]
    counts = Counter()

    def put(block, j, times):
        counts[block, j % q] += times
        for k, u in enumerate(block):
            a, b = split(u)
            residual[0][(j+k) % q] -= times*a
            residual[0][(w-1-j-k) % q] -= times*b
        for t, (low, high) in enumerate(TABLE[block]):
            for k in low:
                residual[t+1][(j+k) % q] -= times
            for k in high:
                residual[t+1][(w-1+int(t == 2)-j-k) % q] -= times

    # Fixed exterior (5,14) gives outer sums 5,11,2,5,10 and schedules S,G,S,S,G.
    for j, u in ((0, 2), (w-1, 3), (1, 7), (w-2, 7)):
        residual[0][j % q] -= u
    for t, places in enumerate(((1, w-2), (0, w-1), (1, 2, w-1)), 1):
        for j in places:
            residual[t][j % q] -= 1
    # The reflected unmatched carry of (4,15) can be anywhere.
    for j in range(q):
        c = residual[2][j] % m
        put((4, 15), w-1-j, c)
        put((5,), w-j, -c)
    # C2 symmetric pair = triple minus double. Cancel any induced C1.
    for j in range(q):
        c = residual[3][j] % m
        put((9, 10), j-1, c)
        put((1, 13, 17, 6), j-4, -c)
        put((9, 11), j-3, c)
        put((5,), j-2, c)
        put((5,), j-1, c)
    for j in range(q):
        c = residual[1][j] % m
        put((15, 9, 5), j-1, c)
        put((10,), j-1, -c)
        for s in (-1, 0, 1):
            put((5,), j+s, -c)
    for j in range(q):
        put((1,), j, residual[0][j] % m)
    if any(x % m for a in residual for x in a):
        raise ArithmeticError(residual)

    d = [0]*w
    d[0], d[-1] = 2, 3
    d[1] = d[-2] = 7
    start = 12

    def write(block, j):
        if j+12 > w//2:
            raise ValueError(f"width {w} too small for this placement")
        for i, u in enumerate(block, j):
            d[i], d[-1-i] = split(u)

    # In each round choose a stride coprime to q so each residue occurs once.
    stride = 9
    while gcd(stride, q) != 1:
        stride += 1
    pending = [[] for _ in range(q)]
    for (block, r), n in counts.items():
        pending[r].extend([block]*(n % m))
    while any(pending):
        for _ in range(q):
            choices = pending[start % q]
            if choices:
                write(choices.pop(), start)
            start += stride

    if profile(d, q, m) != [tuple(a) for a in target]:
        raise ArithmeticError("profile")
    y = d
    for flag in (0, 1, 0):
        y, c = add(y)
        if c[-1] != flag or not any(c) or y == y[::-1]:
            raise ArithmeticError("path")
    pal, c = add(y)
    if any(c) or pal != pal[::-1] or not add(pal)[1][-1]:
        raise ArithmeticError("terminal")
    return d


def actual():
    """A collision at the real pre-growth checkpoint x_3514."""
    v = 196
    for _ in range(3513):
        v = step(v)
    d = list(map(int, str(v)[::-1]))
    target = profile(d, 2, 9)
    u = synthesize(len(d), 2, 9, target)
    # These three 9-to-0 exchanges keep the split sums and tune mod 11.
    for j in (130, 148, 166):
        if (u[j], u[-1-j]) != (9, 0):
            raise ArithmeticError("split", j)
        u[j], u[-1-j] = 0, 9
    if profile(u, 2, 9) != target:
        raise ArithmeticError("comparison")
    n = int("".join(map(str, u[::-1])))
    start = n
    records = []
    for t in range(3513, 3518):
        def fields(a):
            digits = list(map(int, str(a)[::-1]))
            sums = [l+r for l, r in zip(digits, reversed(digits))]
            return ((len(digits), a % 99, sums[0]), fold(digits, 2, 9), max(sums),
                    digits == digits[::-1])
        a, b = fields(v), fields(n)
        if a[0] != b[0] or (t < 3517 and a[1] != b[1]):
            raise ArithmeticError(t, a, b)
        if a[2] < 10 or (b[2] < 10) != (t == 3516) or a[3] or b[3] != (t == 3517):
            raise ArithmeticError(t, a, b)
        records.append((t, *a[0], a[2], b[2]))
        v, n = step(v), step(n)
    if len(str(n)) != 1476 or len(str(v)) != 1476:
        raise ArithmeticError("next growth")
    return start, target, records


def two_predecessors():
    """Match the checkpoint again with an extra genuine incoming step."""
    blocks = ([(2, 17)] + [(1,)]*5 + [(9, 10)]*8 + [(4, 15)]*3
              + [(2, 8)]*6 + [(12,)]*2 + [(2, 12)]*7)
    d = [0]*1474
    for j, block in enumerate(blocks):
        for i, u in enumerate(block, 12*j):
            d[i], d[-1-i] = split(u)
    for j in range(1, 6):
        d[12*j], d[-1-12*j] = 0, 1
    d[0], d[-1] = 1, 1
    d[72], d[-73] = 5, 4
    if profile(add(d)[0], 2, 9) != [(0, 2), (1, 4), (4, 1), (0, 6)]:
        raise ArithmeticError("two-step profile")
    n = int("".join(map(str, d[::-1])))
    real = 196
    for _ in range(3512):
        real = step(real)
    records = []
    for t in range(3512, 3518):
        def read(x):
            s = str(x)
            a = [int(l)+int(r) for l, r in zip(s, reversed(s))]
            return (len(s), x % 99, a[0]), max(a), s == s[::-1]
        a, b = read(real), read(n)
        if (a[0] != b[0] or a[1] < 10 or a[2] or (b[1] < 10) != (t == 3516)
                or b[2] != (t == 3517)):
            raise ArithmeticError(t, a, b)
        records.append((t, *a[0], a[1], b[1]))
        real, n = step(real), step(n)
    if len(str(real)) != 1476 or len(str(n)) != 1476:
        raise ArithmeticError("growth")
    return records


if __name__ == "__main__":
    verify_table()
    _, vectors, records = actual()
    print("Periodic sums", vectors)
    print("step width residue outer true_max substitute_max")
    for record in records:
        print(*record)
    print("With two predecessors")
    for record in two_predecessors():
        print(*record)
