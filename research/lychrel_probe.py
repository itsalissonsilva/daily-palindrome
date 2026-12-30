"""Reproduce the roadmap's finite checks. No pipeline state or publication."""

from collections import Counter


def step(n):
    return n + int(str(n)[::-1])


def classify(s):
    sums = [int(a) + int(b) for a, b in zip(s, reversed(s))]
    if max(sums) < 10:
        return "carry-free"
    if all(p in (0, 11) for p in sums):
        return "overflow"
    return "miss"


def palindrome(n):
    s = str(n)
    return s == s[::-1]


def check(condition, evidence):
    if not condition:
        raise ValueError(evidence)


def signature(n, k):
    s = str(n)
    return len(s), s[:k], s[-k:], n % 99


def completion(n, k):
    """Keep k outer pairs and choose a carry-free interior with the same residue."""
    s = str(n)
    width = len(s) - 2 * k
    check(k > 0 and width >= 4, (n, k))
    base = int(s[:k] + "0" * width + s[-k:])
    block = (n - base) * pow(10, -k, 99) % 99
    return base + block * 10**k


def main():
    counts = Counter()
    for n in range(1, 1_000_000):
        kind = classify(str(n))
        y = step(n)
        actual = "miss"
        if palindrome(y):
            actual = "overflow" if len(str(y)) > len(str(n)) else "carry-free"
        check(kind == actual, (n, y, kind, actual))
        counts[kind] += 1
    print("Decimal inputs 1..999999", dict(counts))

    max_delay = (0, 0)
    for seed in range(1, 196):
        x = seed
        for t in range(1, 25):
            x = step(x)
            if palindrome(x):
                max_delay = max(max_delay, (t, seed))
                break
        else:
            raise ValueError(seed)
    print("Seeds 1..195 all hit by step", max_delay[0])

    x = 196
    best = (0, 0)
    for t in range(2_000):
        s = str(x)
        y = step(x)
        check(not palindrome(y) and classify(s) == "miss", (t, x, y))
        check(x % 9 == 196 * pow(2, t, 9) % 9 and (t < 3 or x % 11 == 0), t)
        k = 0
        while 2 * (k + 1) + 4 <= len(s) and int(s[k]) + int(s[-1-k]) < 10:
            k += 1
        if k > best[0]:
            z = completion(x, k)
            check(signature(z, k) == signature(x, k) and palindrome(step(z)), (t, z))
            best = k, t
            print("Window collision", t, signature(x, k))
        if t == 23:
            z = 900502875998
            for a, b in [(x, z), (y, step(z))]:
                check(signature(a, 4) == signature(b, 4), (a, b))
                check(not palindrome(a) and not palindrome(b), (a, b))
            check(palindrome(step(step(z))) and not palindrome(step(y)), z)
            print("Two matching observations", (x, y, step(y)), (z, step(z), step(step(z))))
        x = y
    print("No hit at steps 1..2000. Widest constructed match (k, t)", best)


if __name__ == "__main__":
    main()
