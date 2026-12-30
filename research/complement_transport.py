"""Direct integer replays of complement transport and the zero-padding obstruction."""
from .first_depth import realize, row, step


def orbit(seed, time):
    for _ in range(time):
        seed = step(seed)
    return seed


def reduced(a):
    if a == 9:
        raise ValueError("A sum of 9 needs the incoming carry")
    return a - 9 * (a > 9)


def certificate(p):
    """Two complementary adjacent pairs, on the full symmetric word."""
    index = {(a, b): i for i, (a, b) in enumerate(zip(p, p[1:])) if 9 not in (a, b)}
    for a, b in sorted(index):
        other = (18-a, 18-b)
        if other not in index or (a in (4, 14) and b in (4, 14)):
            continue
        if reduced(a) + reduced(b) != 9:
            return index[a, b], index[other]
    return None


def check_certificate(n):
    p = row(n)
    ij = certificate(p)
    if ij is None:
        return None
    i, j = ij
    q = row(step(n))
    assert max(p) >= 10
    if len(q) > len(p):
        assert q[i+1] == reduced(p[i]) + reduced(p[i+1])
        assert q[i+1] + q[j+1] == 18 and max(q[i+1], q[j+1]) >= 10
    else:
        assert max(q[i], q[i+1], q[j], q[j+1]) >= 10
    return p[i:i+2], p[j:j+2], ij


def check_nines(n):
    p, q = row(n), row(step(n))
    i = count = 0
    while i < len(p):
        if p[i] != 9:
            i += 1
            continue
        start = i
        while i < len(p) and p[i] == 9:
            i += 1
        left = p[start-1] if start else 0
        right = p[i] if i < len(p) else 0
        if (left > 9) == (right > 9):
            continue
        count += 1
        if len(q) == len(p):
            assert q[start:i] == (9,) * (i-start)
        else:
            assert q[start+1:i] == (9,) * (i-start-1)
            cold_left = left < 9
            assert q[start] == reduced(left) + (10 if cold_left else -1)
            assert q[i] == reduced(right) + (-1 if cold_left else 10)
    return count


def read(word, transition, state):
    for a in word:
        state = transition(state, a)
    return state


def padded(p, transition, state, order):
    """Delete loops at identical (state, length mod order), then reinsert blanks."""
    m = len(p) // 2
    if not m or p[0] < 10 or order < 1:
        raise ValueError("Need a growing outer pair and a positive zero order")
    short, positions, history = [], {}, []
    current = state
    for a in p[:m]:
        current = transition(current, a)
        short.append(a)
        key = current, len(short) % order
        if key in positions:
            keep = positions[key]
            del short[keep:]
            while len(history) > keep:
                del positions[history.pop()]
        else:
            positions[key] = len(short)
            history.append(key)
    if (order+1)*len(short) > m:
        raise ValueError("Insufficient space for this loop reduction")
    half = []
    for a in short:
        half.extend([a] + [0]*order)
    half.extend([0]*(m-len(half)))
    assert read(half, transition, state) == read(p[:m], transition, state)
    return tuple(half) + p[m:len(p)-m] + tuple(reversed(half))


def example_reader(state, a):
    """Noncommuting permutations of three points and a digit sum mod 9."""
    x, residue = state
    return ((1-x if a % 2 == 0 else x+1) % 3, (residue+a) % 9)


def main():
    for seed, start, stop in [(196, 2115, 2118), (1000206827388999999095750, 290, 292)]:
        n = orbit(seed, start)
        for time in range(start, stop+1):
            print(seed, time, len(row(n)), max(row(n)), check_nines(n), check_certificate(n))
            n = step(n)
    x = orbit(196, 2115)
    p = row(x)
    shadow = padded(p, example_reader, (0, 0), 2)
    y = realize(shadow)
    assert y % 9 == x % 9 and p[0] == shadow[0]
    assert max(row(step(y))) <= 9
    s = str(step(step(y)))
    assert s == s[::-1]
    print("padded example", len(shadow), read(shadow[:441], example_reader, (0, 0)),
          "nonzero sums", sum(a != 0 for a in shadow), "next maximum", max(row(step(y))))


if __name__ == "__main__":
    main()
