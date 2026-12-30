"""Read-only finite checks for the classification. Use python -B check.py."""
from itertools import product
from pathlib import Path
import json
import subprocess
import sys

ROOT = Path(__file__).resolve().parent


def words(alphabet, k):
    for i in range(k+1):
        yield from product(alphabet, repeat=i)


def canon(w):
    while w and w[-1] == 0:
        w = w[:-1]
    return w


def digits(n, q):
    a = []
    while n:
        n, d = divmod(n, q)
        a.append(d)
    return tuple(a)


def value(w, q):
    a = 0
    for d in reversed(w):
        a = a*q+d
    return a


def suffix(g, w):
    if g == 'K':
        return (1,)
    return tuple(c for d in w if d or 'Z' not in g
                 for c in ((1, 1) if d == 2 and 'X' in g else (d,)))


def compose(g, h):
    if 'K' in (g, h):
        return 'K'
    return ''.join(sorted(set(g+h)))


def interpret(g, tokens):
    w = ()
    for a in reversed(tokens):
        w = suffix(a, w) if isinstance(a, str) else (a,)+w
    return suffix(g, w)


def eager(w):
    if not w:
        return ()
    d = w[0]
    if d == 0:
        return (1,)
    if d == 1:
        return tuple(c for c in w[1:] if c)
    return (1,)+tuple(c for j in w[1:] for c in ((1, 1) if j == 2 else (j,)))


def compiled(g, tokens):
    # In this example all nonempty replacements end in 1.
    while tokens:
        a, tokens = tokens[0], tokens[1:]
        if isinstance(a, str):
            g = compose(g, a)
            continue
        out = () if g == 'K' else suffix(g, (a,))
        if not out:
            continue
        d = out[0]
        u, t = (((), 'K'), ((), 'Z'), ((1,), 'X'))[d]
        return '', u+(t,)+out[1:]+(g,)+tokens
    return '', eager(suffix(g, ()))


def actions():
    maps = [(0, x, y) for x, y in product(range(3), repeat=2)]
    normalized = 0
    def apply(f, w):
        return canon(tuple(f[d] for d in w))
    for w in words(range(3), 5):
        for f in maps:
            if w:
                tail = apply(f, w[1:])
                emit = (f[w[0]],) if tail or f[w[0]] else ()
                assert emit + tail == apply(f, w)
            for h in maps:
                assert apply(f, apply(h, w)) == apply(tuple(f[d] for d in h), w)
                normalized += 1
    names = ('', 'K', 'Z', 'X', 'XZ')
    for g, h, f in product(names, repeat=3):
        assert compose(g, compose(h, f)) == compose(compose(g, h), f)
        for d in range(3):
            out = lambda m, x: () if m == 'K' else suffix(m, x)
            assert out(compose(g, h), (d,)) == out(g, out(h, (d,)))
        assert suffix(compose(g, h), ()) == suffix(g, suffix(h, ()))
    cases = transitions = 0
    for a in words(range(3), 7):
        if a != canon(a):
            continue
        cases += 1
        g, tokens, w = '', a, a
        while w:
            p = len(w)+w.count(2)
            g, tokens = compiled(g, tokens)
            w = eager(w)
            assert len(w)+w.count(2) <= p
            assert interpret(g, tokens) == w
            transitions += 1
            assert transitions <= cases*24
    assert cases == 3**7
    # Noncanonical gate payloads have a fixed high sentinel outside the bits.
    for width in range(1, 11):
        mod = 1 << width
        def involution(bit, x):
            return 1-bit, (x + (1 if bit == 0 else -1)) % mod
        for x, bit in product(range(mod), range(2)):
            assert involution(*involution(bit, x)) == (bit, x)
        assert len({j % mod for j in range(mod)}) == mod
        for x in range(mod):
            tail = digits(x, 2)+(0,)*(width-len(digits(x, 2)))
            for k in range(width, 0, -1):
                tail = digits((value(tail[1:], 2)+1) % (1 << (k-1)), 2)
                tail += (0,)*(k-1-len(tail))
                assert len(tail) == k-1
    return dict(action_starts=cases, action_steps=transitions,
                normalized_products=normalized)


def minors():
    tested = 0
    for q in range(2, 5):
        for t in range(1, 6):
            for sparse in ((False, True) if q == 2 else (False,)):
                codes = [w for w in product(range(q), repeat=t)
                         if not sparse or all(a or b for a, b in zip(w, w[1:]))]
                if sparse:
                    a, b = 1, 2
                    for _ in range(t):
                        a, b = b, a+b
                    assert len(codes) == a
                for w in codes:
                    inp = (1,)*t+w+(1,)
                    n = value(inp, q)
                    for _ in range(t):
                        ds = digits(n, q)
                        if not sparse or all(a or b for a, b in zip(ds, ds[1:])):
                            n //= q
                    assert digits(n, q) == w+(1,)
                assert len(set(codes)) == len(codes)
                tested += len(codes)
        for a, b in ((1, 3), (2, 0), (3, 5), (5, 1)):
            for t in range(1, 5):
                A = a**t
                B = sum(b*a**i for i in range(t))
                ell, N = 0, 1
                while N <= A+B:
                    ell, N = ell+1, N*q
                rows = {}
                for u in range(N):
                    v = A*u+B
                    rows[v//N] = (u, v % N)
                assert set(range(A)) <= set(rows)
                for c in range(A):
                    u, v = rows[c]
                    n = u+N*(t+1)
                    for _ in range(t):
                        n = a*n+b
                    assert divmod(n, N) == (A*(t+1)+c, v)
                tested += A
    contexts = 0
    for q, t in ((2, 1), (2, 2), (2, 3), (3, 2)):
        words_t = list(product(range(q), repeat=t))
        last = [w for w in words_t if w[-1]]
        for a, b, c, d in product(words_t, words_t, last, last):
            x = value((1,)*t + b + d, q)
            y = value(a + c, q)
            assert (x//(q**t) == y) == (a == b and c == d)
            contexts += 1
    return dict(private_rows=tested, syntactic_contexts=contexts)


def ranks_and_speeds():
    # Compare the two-control switch ranking with direct integer histories.
    cases = 0
    for x, p in product(range(512), range(2)):
        w = digits(x, 2)
        rank, r = 0, p
        for i, d in enumerate(w):
            # A expands 1, B expands live 0.
            if d != r:
                rank += 3
                r = d
            else:
                rank += 1
        count = 0
        while x:
            m, d = divmod(x, 2)
            if p != d:
                p, x = d, 4*m+3*d
            else:
                x = m
            count += 1
            assert count <= rank
        assert count == rank
        cases += 1
    # Two-phase counter, values checked by actual iteration.
    times = []
    for m in range(5):
        x = y = s = ticks = 0
        while True:
            x = (x+1) % (1 << m)
            s += 1
            ticks += 1
            if not x:
                break
        while True:
            y = (y+1) % (1 << s)
            ticks += 1
            if not y:
                break
        assert ticks == 2**m+2**(2**m)
        times.append(ticks)
    # Compare the entire finite grid of round starts with the diagonal.
    for a, b in product(range(50), repeat=2):
        i, j = a, b
        while i and j:
            i -= 1
            j -= 1
        assert (i == j == 0) == (a == b)
    for period in range(1, 13):
        for pushes in range(period+1):
            x = 1
            for j in range(5*period):
                if j % period < pushes:
                    x = 2*x+1
            assert x.bit_length() == 1+5*pushes
    for k in range(1, 70):
        x = 1
        for _ in range(k):
            x = 2*x+1
        assert x.bit_length() == k+1
        for _ in range(k):
            x //= 2
        assert x == 1
    return dict(switch_starts=cases, double_counter_times=times,
                diagonal_checks=2500, excursion_peaks=69)


def main():
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    got = actions() | minors() | ranks_and_speeds()
    print(got, flush=True)
    assert got == json.loads((ROOT/'checks.json').read_text(encoding='utf-8'))
    subprocess.run([sys.executable, '-B', str(ROOT/'involution.py')], check=True, cwd=ROOT)
    for folder in ('frontier', 'collatz', 'reverse_add'):
        subprocess.run([sys.executable, '-B', str(ROOT/folder/'check.py')],
                       check=True, cwd=ROOT)
    print('All classification checks passed.')


if __name__ == '__main__':
    main()
