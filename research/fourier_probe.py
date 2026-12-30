"""Exact checks for the 196 Fourier note. Run with Python 3. No third-party packages."""


def step(x):
    return x + int(str(x)[::-1])


def fingerprint(x, m=36, k=4):
    s = str(x)
    return (len(s), s[:k], s[-k:], tuple(sum(map(int, s[j::m])) for j in range(m)))


def comparison(x, m=36, k=4):
    # Preserve digit sums in each position class, redistributing the interior.
    d = list(map(int, str(x)[::-1]))
    b = [0] * m
    for i in range(k, len(d) - k):
        b[i % m] += d[i]
    for i in range(k, len(d) // 2):
        j = len(d) - 1 - i
        d[j] = min(9, b[j % m])
        b[j % m] -= d[j]
        d[i] = min(9 - d[j], b[i % m])
        b[i % m] -= d[i]
    if len(d) % 2:
        h = len(d) // 2
        d[h], b[h % m] = b[h % m], 0
    assert not any(b) and all(a + c <= 9 for a, c in zip(d, reversed(d)))
    return int("".join(map(str, reversed(d))))


def check_collision():
    x = 196
    for _ in range(3224):
        x = step(x)
    z = comparison(x)
    assert x != z and len(str(x)) == 1355 and fingerprint(x) == fingerprint(z)
    assert (x - z) % (10**36 - 1) == 0
    assert str(step(z)) == str(step(z))[::-1] and str(step(x)) != str(step(x))[::-1]
    print("Matched at t=3224. Length, ends and residue mod 99:", *fingerprint(x)[:3], x % 99)
    return x, z


def check_energy():
    # Low digit first. No floating-point FFT is needed for Parseval's identity.
    d = [6, 9, 1]
    low, equal = [], []
    for t in range(10001):
        s = q = carry = 0
        out = []
        for a, b in zip(d, reversed(d)):
            p = a + b
            s += p
            q += p * p
            carry, y = divmod(p + carry, 10)
            out.append(y)
        if carry:
            out.append(carry)
        if q <= 9 * s:
            low.append(t)
        if q == 11 * s:
            equal.append(t)
        assert out != out[::-1]
        d = out
    assert low == [5, 11, 15, 19, 30, 35, 40, 93, 260] and equal == [10]
    print("Indices with Q <= 9S:", low, "Indices with Q == 11S:", equal)
    assert step(55) == 110 and step(110) == 121


if __name__ == "__main__":
    check_collision()
    check_energy()
