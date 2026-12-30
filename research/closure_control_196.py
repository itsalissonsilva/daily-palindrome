"""Independent replay for the December 17 review of the 196 closure run."""
from .first_depth import realize, row, step
from .exceptional_dynamics import codes, scan
from .spectral_twins import comparison
from .width_return import block

CONTROL = 1000206827388999999095750


def iterate(x, t):
    for _ in range(t):
        x = step(x)
    return x


def extend(p, extra):
    """Repeat positions 41 through 46 on both sides of the odd center."""
    assert len(p) == 131 and extra >= 0
    half = p[:41] + p[41:47]*extra + p[41:65]
    return half + (p[65],) + half[::-1]


def windows(p):
    u = codes(p)[0]
    n = len(p)//2
    marker = ("odd", u[n]) if len(p)%2 else "even"
    w = ("start", *u[:n], marker)
    return set(zip(w, w[1:], w[2:], w[3:]))


def make_control(extra=77):
    parent = iterate(CONTROL, 290)
    before, after = row(parent), row(step(parent))
    assert before[41:47] == (15, 2, 11, 2, 5, 10)
    assert after[41:47] == (11, 6, 2, 5, 11, 1)
    f = scan(before, 0)
    b = scan(before[::-1], 0)[::-1]
    assert (f[40], f[46], b[41], b[47]) == (1, 1, 1, 1)
    x = realize(extend(before, extra))
    y = step(x)
    assert row(y) == extend(after, extra)
    assert windows(row(y)) == windows(after)
    return x, y


def summary(x):
    p = row(x)
    z, masks = block(x)
    f = scan(p, 0)
    return ((len(p), x % 99, p[0], len(masks)), f == f[::-1],
            max(row(step(x))), z == int(str(z)[::-1]))


def check():
    parent, bad = make_control()
    real = iterate(196, 2516)
    assert len(str(parent)) == len(str(bad))
    assert summary(real) == ((1055, 55, 17, 1), False, 18, False)
    assert summary(bad) == ((1055, 55, 17, 1), True, 9, True)
    print("Matched checkpoint data, carry symmetry, next maximum and endpoint palindrome")
    print("196", summary(real))
    print("Control", summary(bad))
    target = windows(row(bad))
    missing = set(target)
    x = iterate(196, 2115)
    triples = set()
    last = None
    checkpoints = 0
    minimum = (10**6, 0)
    for t in range(2115, 4026):
        y = step(x)
        if len(str(y)) > len(str(x)):
            checkpoints += 1
            p = row(x)
            half = p[:len(p)//2]
            triples.update(zip(half, half[1:], half[2:]))
            minimum = min(minimum, (sum(abs(i) for i in codes(p)[2]), t))
            if missing:
                missing.difference_update(windows(p))
                if not missing:
                    last = t
        x = y
    assert (checkpoints, len(triples), len(target), last) == (799, 6859, 62, 3380)
    assert minimum == (26, 2262)
    print("Checkpoints, raw triples, control windows, covered by step, minimum asymmetry")
    print(checkpoints, len(triples), len(target), last, minimum)
    assert summary(iterate(196, 295))[1:] == (True, 18, False)
    assert 69220010 % 99 == 2 and 68220020 % 99 == 11
    assert row(69220010) == row(68220020)
    assert step(69220010) == step(68220020) == 70222306
    assert iterate(69220010, 3) == 445989544
    for n, expected in ((70222306, (False, True)), (comparison(), (True, False))):
        z, masks = block(n)
        assert tuple(bool(m) for m in masks) == expected
        assert (z > int(str(z)[::-1])) == expected[-1]
        print("Two stays, nonzero masks", expected)


if __name__ == "__main__":
    check()
