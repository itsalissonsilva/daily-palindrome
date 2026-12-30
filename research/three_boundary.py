"""Temporal identities and inverse addition for a three-position interior."""
from .alternating_center import column_step


def carries(word):
    f = []
    c = 0
    for x in word:
        c = (x+c)//10
        f.append(c)
    return f


def trace(p):
    """One physical GS pair in units-first coordinates, with its current K."""
    if p[0] != 17:
        raise ValueError("the growth edge must be 17")
    q = column_step(p)
    if q[0] != 8:
        raise ValueError("unexpected stay edge")
    y = column_step(q)
    f, g = carries(p), carries(q)
    k = [g[j]-g[-2-j]-2*(f[-1-j]-f[j]) for j in range(len(p))]
    assert all(abs(a) <= 1 for a in k)
    return q, y, g, k


def invert_digit(u, parity):
    """Invert u=p+f-10b when the parity of p is known."""
    low = (u-parity) % 2
    high = 1 if u == -1 else 0 if u == 10 else low
    p = u-low+10*high
    if not 0 <= p <= 18 or (p != 9 and low != high):
        raise ValueError("illegal code and parity")
    return p, p+high-10*low


def invert_pair(y, g, previous_g):
    """Recover a G input from the output and two consecutive stay traces."""
    n = len(y)-1
    if len(g) != n+1 or len(previous_g) != n:
        raise ValueError("trace lengths")
    q = []
    for j, a in enumerate(y):
        incoming = (g[j-1] if j else 0) + (g[n-j-1] if j < n else 0)
        twice = a+10*(g[j]+g[n-j])-incoming
        if twice % 2:
            raise ValueError("stay parity")
        q.append(twice//2)
    p = [0]*n
    u = q[-1]
    for j in reversed(range(n)):
        left = previous_g[j-1] if j else 0
        right = previous_g[n-2-j] if j < n-1 else 0
        p[j], v = invert_digit(u, (left+right) % 2)
        u = q[j]-v
    if u or trace(p)[:3] != (q, y, g):
        raise ValueError("inconsistent reconstruction")
    return p


def operator(x):
    """Forward-time B=(T-2)/2 on finite traces modulo 9."""
    return [(5*b-a) % 9 for a, b in zip(x, x[1:])]


def power(x, j):
    for _ in range(j):
        x = operator(x)
    return x


def current_sum(columns):
    """Horner evaluation of sum B^j K_j. Input organized by column."""
    s = list(columns[-1])
    for k in reversed(columns[:-1]):
        s = [(a+b) % 9 for a, b in zip(k, operator(s))]
    return s


def check_cut(rows, currents, m):
    """Finite cut identity. Does not require an exact periodic tail."""
    s = current_sum(list(zip(*currents))[:m])
    p = power([a[m] for a in rows], m+1)
    k = power([a[m] for a in currents], m)
    lhs = [(b-4*a) % 9 for a, b in zip(s, s[1:])]
    rhs = [(4*a+2*b) % 9 for a, b in zip(p, k)]
    assert lhs and lhs == rhs
    return len(lhs)


def check():
    from .alternating_center import Exterior
    from .regeneration_ancestry import TARGET
    rows = [Exterior(0).seed_row(TARGET, 3)]
    currents = []
    prev = None
    for _ in range(12):
        q, y, g, k = trace(rows[-1])
        if prev is not None:
            assert invert_pair(y, g, prev) == rows[-1]
        rows.append(y)
        currents.append(k)
        prev = g
    print("exact GS inversions", len(rows)-2)
    print("cut identities", sum(check_cut(rows, currents, m) for m in (1, 4, 9)))
    for sign in (1, -1):
        s = [0]
        for a in [4, 1, 1]*3:
            s.append((4*s[-1]+4*sign*a) % 9)
        assert len(set(s[:-1])) == 9 and s[-1] == 0
        print("normalized clock", sign, s)


if __name__ == "__main__":
    check()
