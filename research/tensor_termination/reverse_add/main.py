"""Exact reverse-and-add checks. Digit tuples and carries start at the units place."""

import argparse
from collections import Counter
from pathlib import Path
import json


def digits(n, b):
    if n <= 0 or b < 2:
        raise ValueError("Expected a positive integer and a base of at least two")
    word = []
    while n:
        n, d = divmod(n, b)
        word.append(d)
    return tuple(word)


def reference(n, b):
    """Independent integer recurrence, including zeroes at the end of n."""
    if n <= 0 or b < 2:
        raise ValueError("Invalid seed or base")
    x, r = n, 0
    while x:
        r = b * r + x % b
        x //= b
    return n + r


def columns(d, b):
    """Add two linked copies of a canonical word and return all outgoing carries."""
    c = 0
    y, out = [], []
    for a, z in zip(d, reversed(d)):
        c, digit = divmod(a + z + c, b)
        y.append(digit)
        out.append(c)
    if c:
        y.append(c)
    return tuple(y), tuple(out)


def canonical(d, b):
    return b >= 2 and bool(d) and d[-1] != 0 and all(0 <= x < b for x in d)


def folded_accepts(d, b, y):
    """Contract the Boolean carry tensor on the proposed input and output."""
    if not canonical(d, b) or not canonical(y, b):
        return False
    L = len(d)
    extra = len(y) - L
    if extra not in (0, 1) or (extra and y[-1] != 1):
        return False
    states = {(0, extra)}
    for i in range(L // 2):
        j = L - i - 1
        s = d[i] + d[j]
        states = {
            (r, h) for u, v in states for r in (0, 1) for h in (0, 1)
            if s + u == y[i] + b*r and s + h == y[j] + b*v
        }
    m = L // 2
    if L % 2:
        return any(2*d[m] + u == y[m] + b*v for u, v in states)
    return any(u == v for u, v in states)


def defect(y):
    """Number of unequal mirror pairs for the actual output width."""
    return sum(y[i] != y[-1-i] for i in range(len(y) // 2))


# Rows are indexed by the pair sums 0, 1 and 2, then by the available end tests.
# End -1 means no center. Other end values are the digit in the center.
BINARY = {
    "I": (("X", "SB", "X"), ()),
    "S": (("S", "S", "X"), (-1, 0)),
    "SB": (("S", "S", "CD"), (-1, 0, 1)),
    "CD": (("X", "E", "CD"), (-1, 1)),
    "E": (("AF", "X", "X"), (0,)),
    "AF": (("AF", "B", "X"), (-1, 0)),
    "B": (("X", "X", "CD"), (1,)),
    "X": (("X", "X", "X"), ()),
}


def advance(q, s, b):
    if b == 2:
        return BINARY[q][0][s]
    if q == "I":
        if s == 0:
            return "X"
        return "S" if s < b else "G" if s == b+1 else "X"
    if (q == "S" and s < b) or (q == "G" and s in (0, b+1)):
        return q
    return "X"


def end(q, center, b):
    if b == 2:
        return center in BINARY[q][1]
    if center == -1:
        return q in ("S", "G")
    if q == "I":
        return center > 0 and (2*center < b or 2*center == b+1)
    return (q == "S" and 2*center < b) or (q == "G" and 2*center in (0, b+1))


def summary(d, b):
    q = "I"
    for i in range(len(d) // 2):
        q = advance(q, d[i]+d[-1-i], b)
    return q, d[len(d) // 2] if len(d) % 2 else -1


def palindrome_next(d, b):
    return canonical(d, b) and end(*summary(d, b), b)


def check_machine(b):
    """Explore the entire product with a separate folded carry construction."""
    start = ("I", True, True, frozenset({(0, 1, 1)}))
    pending, seen = [start], {start}
    for q, initial, no_carry, growth in pending:
        for c in range(-1, b):
            if c == -1:
                ok = not initial and (no_carry or any(u == v for u, v, _ in growth))
            else:
                ok = (not initial or c != 0) and (
                    (no_carry and 2*c < b)
                    or any(2*c + u == w + b*v for u, v, w in growth)
                )
            assert ok == end(q, c, b), (b, q, c, growth)
        for s in range(2*b-1):
            valid = not (initial and s == 0)
            next_growth = frozenset(
                (r, h, s+h-b*v)
                for u, v, w in growth for r in (0, 1) for h in (0, 1)
                if valid and s+u == w+b*r and 0 <= s+h-b*v < b
            )
            state = (advance(q, s, b), False, valid and no_carry and s < b, next_growth)
            if state not in seen:
                seen.add(state)
                pending.append(state)
    return len(seen)


def det(m):
    if not m:
        return 1
    return sum((-1)**j * x * det([row[:j]+row[j+1:] for row in m[1:]])
               for j, x in enumerate(m[0]) if x)


def rank_witness(b):
    """Exact lower minor and an independent check of the linear compression."""
    prefixes = {"I": []}
    pending = ["I"]
    for q in pending:
        for s in range(2*b-1):
            target = advance(q, s, b)
            if target not in prefixes:
                prefixes[target] = prefixes[q] + [s]
                pending.append(target)
    if b == 2:
        basis = ["I", "S", "CD", "E", "AF", "B"]
        suffixes = [[-1], [0], [1], [1, -1], [1, 0], [1, 1]]
    else:
        basis = ["I", "S", "G"]
        suffixes = [[-1], [1, -1], [b+1, -1]]

    def profile(q, suffix):
        for s in suffix[:-1]:
            q = advance(q, s, b)
        return int(end(q, suffix[-1], b))

    def terms(q):
        return [] if q == "X" else ["S", "B"] if q == "SB" else [q]

    rows = {q: [profile(q, suf) for suf in suffixes] for q in prefixes}
    assert len({tuple(row) for row in rows.values()}) == len(prefixes)
    minor = det([rows[q] for q in basis])
    assert abs(minor) == 2
    for q in prefixes:
        for s in range(2*b-1):
            assert Counter(terms(advance(q, s, b))) == Counter(
                term for t in terms(q) for term in terms(advance(t, s, b))
            )
        for c in range(-1, b):
            assert int(end(q, c, b)) == sum(end(t, c, b) for t in terms(q))
    return dict(base=b, product_states=check_machine(b), prefixes=prefixes,
                suffixes=suffixes, rows=rows, basis=basis, determinant=minor)


def check_word(n, b):
    d = digits(n, b)
    y, carries = columns(d, b)
    assert y == digits(reference(n, b), b)
    assert folded_accepts(d, b, y)
    assert not folded_accepts(d, b, ((y[0]+1) % b,)+y[1:])
    pal = y == y[::-1]
    assert (defect(y) == 0) == pal == palindrome_next(d, b)
    if not carries[-1]:
        assert pal == (not any(carries))
    return carries[-1], pal


def census(b, bound):
    counts = Counter(check_word(n, b) for n in range(1, bound+1))
    return dict(base=b, inputs=bound, same=counts[0, True]+counts[0, False],
                overflow=counts[1, True]+counts[1, False],
                same_pal=counts[0, True], overflow_pal=counts[1, True])


def first_hit(n, b, cap):
    for t in range(cap+1):
        m = reference(n, b)
        if m == 2*n:
            return t, n
        n = m
    return None, None


def scan(b, limit=3000, cap=300):
    delays = [first_hit(i, b, cap)[0] for i in range(1, limit+1)]
    missed = [i for i, t in enumerate(delays, 1) if t is None]
    return dict(base=b, limit=limit, cap=cap, initial=delays.count(0),
                hit=limit-len(missed), max_observed_delay=max(t for t in delays if t is not None),
                no_hit_by_cap=len(missed), first_no_hit_by_cap=missed[0] if missed else None)


def binary_orbit():
    n = 22
    entry = []
    for _ in range(4):
        entry.append(format(n, "b"))
        assert n*2 != reference(n, 2)
        n = reference(n, 2)
    for k in range(1, 129):
        A = "10" + "1"*(k+1) + "01" + "0"*(k+1)
        B = "11" + "0"*(k-1) + "1000" + "1"*(k-1) + "01"
        D = "11" + "0"*(k+1) + "10" + "1"*k + "01"
        for w in (A, B, A+"0", D):
            assert n == int(w, 2) and w != w[::-1]
            assert not check_word(n, 2)[1]
            n = reference(n, 2)
    return dict(prefix=entry, blocks_checked=128, seed=22, base=2)


def trace_196(steps=2115):
    n, prefix = 196, []
    modes, ranges = Counter(), {}
    for t in range(steps):
        d = digits(n, 10)
        y, carries = columns(d, 10)
        m = reference(n, 10)
        assert y == digits(m, 10) and folded_accepts(d, 10, y)
        assert d != d[::-1] and defect(y) > 0 and not palindrome_next(d, 10)
        mode = "overflow" if carries[-1] else "same"
        modes[mode] += 1
        counts = ranges.setdefault(mode, [])
        counts.append((sum(carries), defect(y)))
        if t < 12:
            prefix.append(dict(step=t, n=n, next=m, outgoing=carries,
                               sums=[a+z for a, z in zip(d, reversed(d))],
                               mismatched_output_pairs=defect(y)))
        n = m
    for k, pairs in ranges.items():
        ranges[k] = {key: [min(col), max(col)]
                     for key, col in zip(("carry_count", "mismatched_pairs"), zip(*pairs))}
    d = digits(n, 10)
    return dict(seed=196, cap=steps, status="unresolved", prefix=prefix,
                steps_by_width=modes, ranges=ranges, end_width=len(d),
                end_outer_sums=[d[i]+d[-i-1] for i in range(4)])


def main():
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="Verify the stored results without writing")
    args = parser.parse_args()
    assert not folded_accepts((1, 0), 10, (1, 1))
    assert not folded_accepts((1,), 10, (2, 0))
    assert not folded_accepts((1,), 10, (2, 2))
    assert not folded_accepts((9,), 10, (8,))
    assert not palindrome_next((1, 0), 10)
    assert check_word(6, 2) == (1, True)
    assert check_word(29, 10) == (1, True)
    ranks = [rank_witness(b) for b in range(2, 17)]
    grid = [census(b, min(20000, b**5-1)) for b in range(2, 13)]
    totals = {k: sum(row[k] for row in grid) for k in grid[0] if k != "base"}
    assert totals["same"] == 71657
    extras = [census(2, 2**16-1), census(3, 3**9-1)]
    extras.extend(census(b, b**3-1) for b in range(13, 17))
    scans = [scan(b) for b in range(2, 17)]
    assert scans[0]["first_no_hit_by_cap"] == 22
    assert scans[8]["first_no_hit_by_cap"] == 196
    expected = {1: 0, 19: 2, 29: 1, 89: 24, 194: 3, 1000206827388999999095750: 293}
    controls = []
    for n, delay in expected.items():
        t, y = first_hit(n, 10, 300)
        assert t == delay, (n, t)
        controls.append(dict(seed=n, first_hit=t, palindrome=y))
    assert summary(digits(194, 10), 10) == summary(digits(196, 10), 10)
    assert columns(digits(194, 10), 10)[1] == columns(digits(196, 10), 10)[1]
    data = dict(census=grid, totals=totals, extra_censuses=extras,
                ranks=ranks, scans=scans, decimal_controls=controls,
                binary=binary_orbit(), decimal_196=trace_196())
    output = Path(__file__).with_name("results.json")
    encoded = (json.dumps(data, indent=2, sort_keys=True) + "\n").encode("utf-8")
    if args.check:
        if output.read_bytes() != encoded:
            raise SystemExit("The stored reverse-and-add results differ from the recomputation")
        print("Verified reverse_add/results.json")
        return
    output.write_bytes(encoded)
    print(totals)
    print(data["decimal_196"])
    print(controls)
    print([s["first_no_hit_by_cap"] for s in scans])


if __name__ == "__main__":
    main()
