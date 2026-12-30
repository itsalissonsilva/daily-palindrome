"""Construct two completions matching the ends and residue of a checkpoint.

Run python -B -m research.credit_completion from the repository root.
"""
from research.credit_blocks import common
from research.credit_reverse import cost, gap
from research.energy_tail import pairs, step


def completion(n, k, h, crossing=False):
    """Return the starting integer. The core ends in 2, or in 3 after 6."""
    s = str(n)
    if n <= 0 or min(k, h) < 1 or len(s) < 2*(k+2+h):
        raise ValueError("need positive arguments and space for the protected core")
    cycle = "36" if crossing else "248751"
    digit = cycle[-h % len(cycle)]
    base = int(s[:k]+digit*(len(s)-2*k-2)+"00"+s[-k:])
    power = 10**k
    return base + ((n-base)*pow(power, -1, 99) % 99)*power


def check(n, k, h):
    s = str(n)
    length = len(s)
    w = pairs(n)[:k]
    for _ in range(h):
        if w:
            w = common(w)
    m = len(w)
    credit = sum(map(cost, w))
    lower = 2*credit-20*(length+h)
    upper = 2*credit-20*length+364*(k+2+h-m)
    for crossing in (False, True):
        x = completion(n, k, h, crossing)
        assert len(str(x)) == length and (x-n) % 99 == 0
        assert str(x)[:k] == s[:k] and str(x)[-k:] == s[-k:]
        cycle = "36" if crossing else "248751"
        for j in range(h+1):
            b = k+2+j
            assert str(x)[b:-b] == cycle[(j-h) % len(cycle)]*(len(str(x))-2*b)
            if j == h:
                break
            if crossing and j == h-1:
                assert gap(pairs(x)) >= 36*length-112*b
            x = step(x)
        assert pairs(x)[:m] == w
        g = gap(pairs(x))
        assert g >= lower
        assert g <= (-18*length+360*(k+2+h) if crossing else upper)
    return lower, upper


if __name__ == "__main__":
    by_width = {}
    for k in (1, 9, 31, 99):
        for h in range(1, 65):
            by_width.setdefault(20*(k+2+h), []).append((k, h))
    x = 196
    for length in sorted(by_width):
        while len(str(x)) < length:
            x = step(x)
        assert len(str(x)) == length
        for k, h in by_width[length]:
            assert check(x, k, h)[1] <= 0
    print("Checked 512 completions at 256 checkpoint and horizon choices.")
