"""Recover a full stay and its output from a ternary current and residues.

Units first. A physical pair has n input sums and n+1 output sums.
The same reconstruction works on a strip with F=0 at both ends.
"""
from .three_boundary import carries, trace


def residues(r, k):
    if len(k) != len(r) or not r or any(abs(x) > 1 for x in k):
        raise ValueError("current")
    if any(not 0 <= x <= 8 for x in r):
        raise ValueError("residue")
    p = [0]+r+[0]
    a = [0]+k+[0]
    return [(2*(x+y)+b-c) % 9
            for x, y, b, c in zip(p, p[1:], a, a[1:])]


def intervals(r, k, end_bit=0):
    """Give the endpoints, fixed forward bit and possible mixed stays."""
    n = len(r)
    y = residues(r, k)
    left = 0
    uncertain = []
    mixed = []
    for j in range(1, n+1):
        if j < n and k[j-1] == k[j] != 0 and y[j] == 0:
            (mixed if r[j] else uncertain).append(j)
        if j == n or (r[j] and k[j]):
            yield left, j, end_bit if j == n else int(k[j] > 0), mixed, uncertain
            left = j
            uncertain, mixed = [], []


def mixed_sites(r, k):
    return [j for _, _, _, _, unknown in intervals(r, k) for j in unknown[:-1]]


def flat_sites(r, k):
    return [j for j in range(1, len(r)) if r[j-1] == r[j] == k[j-1] == k[j] == 0]


def stay(r, k, extra, end_bit=0):
    """Recover both stay traces up to a column with a known common carry."""
    if set(extra) != set(mixed_sites(r, k)) or any(x not in (0, 1) for x in extra.values()):
        raise ValueError("exception bits")
    f, h = [0], [0]
    for a, b, end, mixed, unknown in intervals(r, k, end_bit):
        changes = set(mixed) | {j for j in unknown[:-1] if extra[j]}
        check = (f[a] + sum(abs(x) for x in k[a:b]) + len(changes) + end) % 2
        if check:
            if not unknown:
                raise ValueError("inconsistent anchor")
            changes.add(unknown[-1])
        for j in range(a+1, b+1):
            h.append(f[j-1] ^ abs(k[j-1]))
            f.append(h[j] ^ int(j in changes))
        assert f[b] == end

    if h[-1] != end_bit:
        raise ValueError("mixed carry at the cut")
    d = [(x-z-c)//2 for x, z, c in zip(f, h[1:], k)]
    if any(x and u for x, u in zip(d, r)):
        raise ValueError("mixed growth away from zero")
    return f, h, d


def recover(r, k, extra):
    """Return the output sums, forward and reflected stay bits and growth D.

    Bits specify mixed stays except the last per interval, and q=9 in flat
    zero pairs. Actual realizability still requires forward replay.
    """
    if set(extra) != set(mixed_sites(r, k)+flat_sites(r, k)) or any(x not in (0, 1) for x in extra.values()):
        raise ValueError("exception bits")
    y = residues(r, k)
    n = len(r)
    f, h, d = stay(r, k, {j: extra[j] for j in mixed_sites(r, k)})
    out = []
    for j, v in enumerate(y):
        lo = f[j-1] if j else 0
        hi = h[j+1] if j < n else 0
        if (lo+hi-v) % 2:
            out.append(v+9)
        elif v or f[j] != lo:
            out.append(v if v else 18*lo)
        else:
            # Equal incoming and outgoing bits allow 9, as well as 0 or 18.
            nine = 1 if r[j] else extra[j]
            out.append(18*(lo ^ nine))
    return out, f, h, d


def validate(p):
    """Round-trip check on an actual symmetric input, including both ends."""
    q, y, g, k = trace(p)
    r = [a % 9 for a in p]
    mixed = [x ^ z for x, z in zip(g, g[::-1])]
    bits = {j: mixed[j] for j in mixed_sites(r, k)}
    bits.update({j: int(q[j] == 9) for j in flat_sites(r, k)})
    f = carries(p)
    d = [b-a for a, b in zip(f, f[::-1])]
    assert recover(r, k, bits) == (y, g, g[::-1], d)
    return bits
