"""Check the GSSS wave boundary and replay full decimal additions."""

import json
from pathlib import Path
import random


W = (5, 18, 4, 8, 1, 15, 4, 0, 5)
F = (2, 1, 3, 5, 5, 5, 6, 1, 0)
H = (1, 3, 5, 5, 6, 6, 1, 2, 2)


def norm(sums, carry):
    digits = []
    for value in sums:
        carry, digit = divmod(value + carry, 10)
        digits.append(digit)
    return digits, carry


def fold(digits):
    return [x + y for x, y in zip(digits, reversed(digits))]


def wave(a, length):
    return [W[(a + i) % 9] for i in range(length)]


def pad(prefix, core):
    return prefix + core + prefix[::-1]


def cyclic_bits(values):
    """Return the outgoing carry at each site of a resetting ring."""
    assert any(x != 9 for x in values)
    carry = 0
    bits = []
    for x in values * 2:
        carry = int(x + carry >= 10)
        bits.append(carry)
    return bits[len(values):]


def check_boundary(prefixes):
    row = list(W)
    f = [0] * 9
    h = [0] * 9
    ring = []
    for j in range(4):
        assert all(row[i] != 9 or row[i - 1] != 9 for i in range(9))
        low = cyclic_bits(row)
        high = cyclic_bits(row[::-1])[::-1]
        ring.append((row, low, high))
        if j:
            for i in range(9):
                f[i] |= low[i - 1] << (j - 1)
                h[i] |= high[i] << (j - 1)
        left = [(x + low[i - 1]) % 10 for i, x in enumerate(row)]
        right = [(x + high[(i + 1) % 9]) % 10 for i, x in enumerate(row)]
        row = [x + right[i if j else i - 1] for i, x in enumerate(left)]
    assert row == wave(3, 9)
    assert tuple(f) == F and tuple(h) == H
    for phase, prefix in enumerate(prefixes):
        a = 3 * phase
        assert len(prefix) == 34 and prefix[-1] == W[a - 1]
        p = prefix
        for j, (_, low, high) in enumerate(ring):
            assert p[0] == (10, 1, 2, 5)[j] and max(p) >= 10
            lo, forward = norm(p, 0)
            hi, growth = norm(p[::-1], high[a])
            assert forward == low[a - 1] and growth == int(j == 0)
            hi.reverse()
            if not j:
                assert lo[0] == 0 and growth == 1
                hi = [1] + hi[:-1]
            else:
                assert lo != hi
            p = [x + y for x, y in zip(lo, hi)]
        assert p == prefixes[(phase + 1) % 3]
    return [p for p, _, _ in ring]


def step(a, core):
    """Compute the exact next phase, trimmed core and change in padding."""
    assert 0 <= a < 9 and core == core[::-1]
    assert all(0 <= x <= 18 for x in core)
    assert len(core) % 2 == 0 or core[len(core) // 2] % 2 == 0
    x = pad(wave(a, 9), core)
    for j in range(4):
        forward = int(W[a - 1] >= 10) if j == 0 else (F[a] >> (j - 1)) & 1
        y, reverse = norm(x, forward)
        if j == 0:
            y.append((W[a - 1] + reverse) % 10)
        else:
            assert reverse == (H[a] >> (j - 1)) & 1
        x = fold(y)
    k = 0
    while 2 * k + 2 <= len(x) and x[k] == W[(a + 3 + k) % 9]:
        k += 1
    assert k >= 3
    b = (a + 3 + k) % 9
    middle = x[k:len(x) - k]
    assert (2 * b + len(middle) - 2 * a - len(core)) % 9 == 7
    return b, middle, k - 9


def split(row):
    m = len(row) // 2
    digits = [(x + 1) // 2 for x in row[:m]] + [x // 2 for x in row[m:]]
    assert fold(digits) == row
    return int("".join(map(str, digits)))


def replay(prefixes, phase, n, core):
    row = pad(prefixes[phase] + wave(3 * phase, n), core)
    a = (3 * phase + n) % 9
    b, result, d = step(a, core)
    num = split(row)
    for j in range(4):
        digits = str(num)
        sums = fold(list(map(int, digits)))
        assert sums[0] == (10, 1, 2, 5)[j] and max(sums[:34]) >= 10
        num += int(digits[::-1])
        assert len(str(num)) == len(digits) + int(j == 0)
        assert str(num) != str(num)[::-1]
    assert b == (3 * (phase + 1) + n + d) % 9
    out = prefixes[(phase + 1) % 3] + wave(3 * (phase + 1), n + d)
    assert fold(list(map(int, str(num)))) == pad(out, result)


def check():
    path = Path(__file__).with_name("gsss_reach.json")
    prefixes = json.loads(path.read_text(encoding="utf-8"))["paths"]["asymmetric"]["rows"]
    ring = check_boundary(prefixes)
    rng = random.Random(134)
    tested = 0
    for phase in range(3):
        for n in range(9, 27):
            for i in range(50):
                half = [rng.randrange(19) for _ in range(i // 2)]
                core = pad(half, [2 * rng.randrange(10)] if i % 2 else [])
                replay(prefixes, phase, n, core)
                tested += 1
    return ring, tested


if __name__ == "__main__":
    rows, count = check()
    print("Ring rows", *rows, sep="\n")
    print(f"Verified {count} full decimal rounds.")
