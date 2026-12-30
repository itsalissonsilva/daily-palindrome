"""Exact minors of the folded one-step asymmetry tensor."""

from itertools import product


def half_energy(word, mask=None, center=()):
    """Return twice the antisymmetric energy of the normalized sum."""
    p = word + center + word[::-1]
    y = []
    c = 0
    for u in p:
        c, digit = divmod(u + c, 10)
        y.append(digit)
    if mask is not None and c != mask:
        return 0
    if c:
        y.append(1)
    return sum((y[i] - y[-1 - i]) ** 2 for i in range(len(y) // 2))


def disparity_cost(word):
    """Independently compute the same quantity using the two carry laws."""
    low = [0]
    for x in word:
        low.append(int(x + low[-1] >= 10))
    high = [low[-1]]
    for x in reversed(word):
        high.append(int(x + high[-1] >= 10))
    high.reverse()
    prev = total = 0
    for i, x in enumerate(word):
        a, f = low[i : i + 2]
        b, e = high[i : i + 2]
        if high[0]:
            total += (x - 10 * f - b - prev) ** 2
            prev = x - f - 10 * b
        else:
            total += (a != e) + 80 * (f != b)
    return total


def det(matrix):
    """Bareiss elimination with integral pivots."""
    a = [list(row) for row in matrix]
    n = len(a)
    sign = prev = 1
    for k in range(n - 1):
        r = next((i for i in range(k, n) if a[i][k]), None)
        if r is None:
            return 0
        if r != k:
            a[k], a[r] = a[r], a[k]
            sign = -sign
        pivot = a[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                a[i][j], remainder = divmod(
                    pivot * a[i][j] - a[i][k] * a[k][j], prev
                )
                assert not remainder
        prev = pivot
    return sign * a[-1][-1]


# A and B represent 10 and 11. Each list gives ordered row or column indices.
MINORS = {
    None: ("100 109 10A 19A 1A9 999 99A 99B 9A0 9A1 9A9 A09",
           "000 001 00A 09A 100 900 910 999 99A 99B A00 B00"),
    0: ("100 109 10A 19A 1A9 999", "000 00A 09A 999 99A 9A0"),
    1: ("999 99A 99B 9A0 9A1 9A8 9A9 9B9 A09 A19",
        "000 001 100 900 910 999 99A 99B A00 B00"),
}


ODD_MINORS = {
    None: ("100 109 10A 19A 999 99A 99B 9A0 9A1 9A9 A09",
           "000 001 0A0 100 900 910 990 9A0 9A1 A00 B00"),
    0: ("100 109 10A 19A 999", "000 0A0 900 9A0 A00"),
    1: ("999 99A 99B 9A0 9A1 9A8 9A9 9B9 A09",
        "000 001 100 900 910 9A0 9A1 A00 B00"),
}


def minor(mask, left=0, right=0, center=()):
    def words(s):
        return [tuple(int(x, 12) for x in w) for w in s.split()]

    indices = ODD_MINORS if center else MINORS
    ulist, vlist = map(words, indices[mask])
    return [
        [half_energy(u[:1] * left + u + v + v[-1:] * right, mask, center)
         for v in vlist]
        for u in ulist
    ]


def main():
    count = 0
    for word in product(range(19), repeat=4):
        if word[0]:
            assert half_energy(word) == disparity_cost(word)
            count += 1
    print(f"Checked {count} legal half-words of length four")
    for center, mask in product([(), (4,)], MINORS):
        a = minor(mask, center=center)
        n = len(a)
        d = det(a)
        assert d
        assert minor(mask, right=1, center=center) == a
        delta = [[y - x for x, y in zip(xs, ys)]
                 for xs, ys in zip(a, minor(mask, left=1, center=center))]
        for k in range(n + 1):
            b = [[x + k * z for x, z in zip(xs, zs)]
                 for xs, zs in zip(a, delta)]
            assert minor(mask, left=k, right=2, center=center) == b
            assert det(b) == d
        print(f"center={center}, mask={mask}, size={n}, determinant={d}")


if __name__ == "__main__":
    main()
