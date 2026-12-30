"""Decode periodic K histories at a reset and verify a three-tile return."""
from .three_boundary import invert_digit, trace
from .three_lift import stay
from .self_similar_interior import tiled, wrap


def pull(currents, edge, bits, exceptions):
    """The cut m has K_m=0, p_m=edge, F_m=H_m=H_{m+1}=bits."""
    period = len(currents)
    width = len(currents[0])
    if not width or any(len(k) != width for k in currents):
        raise ValueError("strip shape")
    if not len(edge) == len(bits) == len(exceptions) == period or 9 in edge:
        raise ValueError("cut data")

    def right(t):
        return (t+1) % period

    # Pull residues from the tile, then decode the two stay carries.
    r = [[0]*width+[x % 9] for x in edge]
    for j in range(width, 0, -1):
        for t, k in enumerate(currents):
            here = k[j] if j < width else 0
            r[t][j-1] = (5*(r[right(t)][j]-k[j-1]+here)-r[t][j]) % 9
    if any(a[0] != 8 for a in r):
        raise ValueError("edge residue")
    data = [stay(a[:-1], k, e, b)
            for a, k, e, b in zip(r, currents, exceptions, bits)]
    p = [[0]*width+[x] for x in edge]
    v = [x-9*int(x > 9) for x in edge]
    for j in range(width, 0, -1):
        for t, (f, h, d) in enumerate(data):
            hi = h[j+1] if j < width else bits[t]
            twice = p[right(t)][j]-f[j-1]-hi+10*(f[j]+h[j])
            if twice % 2 or not 0 <= twice <= 36:
                raise ValueError("stay sum")
            old_f, old_h, _ = data[t-1]
            parity = ((old_f[j-2] if j > 1 else 0)+old_h[j]) % 2
            u = twice//2-v[t]
            x, v[t] = invert_digit(u, parity)
            if x % 9 != r[t][j-1] or v[t]-u != 11*d[j-1]:
                raise ValueError("growth code")
            p[t][j-1] = x
    if any(a[0] != 17 for a in p):
        raise ValueError("outer sum")
    return [a[:-1] for a in p]


def certify(currents, phase=0, high=False, exceptions=None):
    """Return seed digits only after exact replay. Requires a periodic witness."""
    period = len(currents)
    if not period or period % 36:
        raise ValueError("period must be a positive multiple of 36")
    if exceptions is None:
        exceptions = [{} for _ in currents]
    edge = tiled(period, phase, high)
    prefixes = pull(currents, edge, [int(high)]*period, exceptions)
    length = 9+(1-2*phase) % 3

    def row(t):
        return wrap(prefixes[t % period], tiled(length+t, phase+t, high))

    for t, k in enumerate(currents):
        p = row(t)
        if p != p[::-1]:
            raise ValueError("asymmetric row")
        q, out, g, computed = trace(p)
        m = len(k)
        if computed[:m] != k or out != row(t+1):
            raise ValueError("autonomous replay")
        if g[m] != high or g[-1-m] != high or g[-2-m] != high:
            raise ValueError("stay cut")
    first = row(0)
    return "".join(str((x+int(2*j < len(first)-1))//2)
                   for j, x in enumerate(first))
