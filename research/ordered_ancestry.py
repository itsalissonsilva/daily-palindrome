"""Ordered decimal ancestry. Run with python -B -m research.ordered_ancestry."""
from itertools import product
from math import comb
from research.first_depth import row, step

CONTROL = 1000206827388999999095750


def layer(p):
    c = [0]
    digits = []
    for u in p:
        f, v = divmod(u+c[-1], 10)
        digits.append(v)
        c.append(f)
    if c[-1]:
        digits.append(1)
    return tuple(a+b for a, b in zip(digits, reversed(digits))), tuple(c)


def history(n, depth):
    tapes = []
    p = row(n)
    for _ in range(depth):
        p, c = layer(p)
        n = step(n)
        if p != row(n):
            raise ArithmeticError("forward")
        tapes.append(c)
    return p, tapes


def multiply(p, g):
    if not g:
        return [2*x for x in p]
    return [a+b for a, b in zip([0]+list(p), list(p)+[0])]


def correction(c):
    # Include the carry entering the extra top digit but no outgoing carry there.
    v = [a-10*b for a, b in zip(c, c[1:])]
    if c[-1]:
        v.append(1)
    return [a+b for a, b in zip(v, reversed(v))]


def offset(tapes):
    d = [0]*(len(tapes[0])-1)
    for c in tapes:
        if len(d)+1 != len(c):
            raise ValueError("width")
        d = [a+b for a, b in zip(multiply(d, c[-1]), correction(c))]
    return d


def decode(tapes):
    """Compute from carries alone, not from a candidate endpoint or initial row."""
    if sum(1-c[-1] for c in tapes) < 5:
        raise ValueError("need five stays")
    return tuple(x % 32 for x in offset(tapes))


def inverse(target, tapes):
    """Exact row or None. Remove all stays and all growths algebraically, then
    enforce the row bounds, parity, and each actual carry bit by forward replay.
    """
    if not tapes:
        raise ValueError("provide at least one layer")
    g = sum(c[-1] for c in tapes)
    factor = 1 << (len(tapes)-g)
    adj = offset(tapes)
    if len(adj) != len(target):
        return None
    q = []
    for a, b in zip(target, adj):
        v, r = divmod(a-b, factor)
        if r or v < 0:
            return None
        q.append(v)
    for _ in range(g):
        u = [0]
        for v in q:
            u.append(v-u[-1])
        if u[-1] or min(u) < 0:
            return None
        q = u[1:-1]
    if (not q or q[0] == 0 or max(q) > 18 or q != q[::-1]
            or len(q) % 2 and q[len(q)//2] % 2):
        return None
    seed = p = tuple(q)
    for c in tapes:
        p, actual = layer(p)
        if actual != tuple(c):
            return None
    return seed if p == tuple(target) else None


def lift_check(n, d):
    target, tapes = history(n, d)
    g = sum(c[-1] for c in tapes)
    start = row(n)
    spread = [sum(v*comb(g, i-j) for j, v in enumerate(start) if 0 <= i-j <= g)
              for i in range(len(target))]
    lhs = tuple((a << (d-g))+b for a, b in zip(spread, offset(tapes)))
    if lhs != target or inverse(target, tapes) != start:
        raise ArithmeticError("inverse")
    if d-g >= 5 and target != decode(tapes):
        raise ArithmeticError("decoder")
    return target, tapes


def zero_check(seed, steps):
    words = [row(seed)]
    flags = []
    for _ in range(steps):
        q, c = layer(words[-1])
        flags.append(c[-1])
        words.append(q)
    found = expanded = length = 0
    for t, w in enumerate(words[1:], 1):
        l = 0
        while l < len(w):
            if w[l]:
                l += 1
                continue
            r = l
            while r < len(w) and not w[r]:
                r += 1
            if r-l >= 3:
                found += 1
                left = l
                for s in range(t-1, -1, -1):
                    left -= flags[s]
                    block = words[s][left:r]
                    if left < 1 or len(block) != r-left or set(block) not in ({0}, {9}):
                        raise ArithmeticError("run", t, l, r, s)
                    if block[0] == 9:
                        if t-s > 4*(l-left)+4:
                            raise ArithmeticError("age")
                        expanded += int(l > left)
                        length = max(length, len(block))
                        break
                else:
                    if seed == 196:
                        raise ArithmeticError("anchor")
            l = r
    return found, expanded, length


def parity_check(limit=6):
    seen = {}
    for k in range(1, limit+1):
        for a in product(range(19), repeat=(k+1)//2):
            if not a[0] or k % 2 and a[-1] % 2:
                continue
            p = a+a[:k//2][::-1]
            q, c = layer(p)
            bits = tuple(x%2 for i, x in enumerate(a) if c[-1] or q[i] == 9)
            key = (c[-1], q, bits)
            if seen.setdefault(key, p) != p:
                raise ArithmeticError(key, p)
    return len(seen)


def check():
    q, cs = lift_check(9219, 10)
    wrong = tuple(v % 32 for v in offset(cs))
    if max(q) >= 10 or max(wrong) < 10:
        raise ArithmeticError("ten-layer control")
    actual, _ = lift_check(196, 2115)
    if len(actual) != 882:
        raise ArithmeticError("196")
    bad, tapes = lift_check(CONTROL, 292)
    if max(bad) >= 10 or decode(tapes[-11:]) != bad:
        raise ArithmeticError("delayed failure")
    if (not all(any(c) for c in tapes) or sum(c[-1] for c in tapes) != 107
            or "".join("SG"[c[-1]] for c in tapes[-11:]) != "SGGSSSGSSSG"
            or any(bad[j:j+3] == (0, 0, 0) for j in range(len(bad)-2))):
        raise ArithmeticError("delayed ancestry")
    words, old = history(196, 3460)
    if words != decode(old[-11:]):
        raise ArithmeticError("eleven-layer replay")
    first = next(i for i, a in enumerate(words) if a >= 10)
    if first != 16:
        raise ArithmeticError("exterior")
    return dict(ten=wrong, actual=q, parity=parity_check(),
                runs=zero_check(196, 2115), first=first, control=len(bad))


if __name__ == "__main__":
    print(check())
