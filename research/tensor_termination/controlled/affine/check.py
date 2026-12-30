"""Reproduce affine witnesses and exact logarithmic interval checks."""
import argparse
import itertools
import json
from fractions import Fraction as F
from math import gcd, lcm
from pathlib import Path


def step(program, p, n):
    z, d = divmod(n, 2)
    q, a, b = program[p][d]
    return q, a*z + b


def cycles(succ):
    seen = set()
    for root in sorted(succ):
        path = {}
        u = root
        while u in succ and u not in seen and u not in path:
            path[u] = len(path)
            u = succ[u]
        if u in path:
            yield list(path)[path[u]:]
        seen.update(path)


def analyze(program, m=0, stop=1):
    """Graph with optional residue refinement and finite target [1, stop]."""
    D = 2**m
    V = list(itertools.product(range(len(program)), range(D)))

    def vertex(p, n):
        return p, n % D

    def transition(p, n):
        q, a, b = program[p][n % 2]
        h, value = step(program, p, n)
        assert q == h and value > 0 and a > 0
        return vertex(p, n), vertex(q, value), F(a, 2), b - F(a*(n % 2), 2)

    E = [transition(p, n) for p in range(len(program)) for n in range(1, 2*D+1)]
    v = dict.fromkeys(V, F(1))
    for _ in V:
        old = v.copy()
        for u, t, ratio, _ in E:
            v[u] = max(v[u], ratio * old[t])
        if old == v:
            break
    else:
        return {"expanding_graph_cycle": True}
    scale = 2*lcm(*(s.denominator for s in v.values()))
    w = {u: int(s*scale) for u, s in v.items()}
    M = 2*D*lcm(*w.values())
    C = 0
    lam = F(0)
    for u, t, a, b in E:
        r, c = w[t] * a / w[u], w[t] * b
        assert r <= 1 and c.denominator == 1
        C = max(C, int(c))
        if r < 1:
            lam = max(lam, r)
    tight = {}
    shifts = {}
    L = 0
    for u in V:
        p, residue = u
        for n in range(residue or D, M//w[u] + 1, D):
            L += 1
            start, t, a, b = transition(p, n)
            assert start == u
            if w[t]*a == w[u]:
                y = n*w[u]
                c = int(w[t]*b)
                target = (y+c-1) % M + 1
                assert target % w[t] == 0 and target // w[t] % D == t[1]
                tight[u, y] = t, target
                shifts[u, y] = c
    lifted = []
    for loop in cycles(tight):
        delta = sum(shifts[s] for s in loop)
        assert delta >= 0 and delta % M == 0
        for copies in [0, 1, 17]:
            u, y = loop[0]
            z = y + copies*M
            p, n = u[0], z//w[u]
            for _ in loop:
                p, n = step(program, p, n)
            assert vertex(p, n) == u and w[u]*n == z + delta
        lifted.append([len(loop), delta])

    # Checked finite box for cycles containing a strict transition.
    R = 1 + (L*C)//(1-lam)
    box = R + L*C
    assert box < 10**6
    succ = {}
    for p in range(len(program)):
        for n in range(1, box//min(w.values()) + 1):
            u = vertex(p, n)
            if w[u]*n <= box:
                succ[p, n] = step(program, p, n)

    def strict(pair):
        u, t, a, _ = transition(*pair)
        return w[t]*a < w[u]

    mixed = [c for c in cycles(succ) if any(map(strict, c))]
    for loop in mixed:
        for x in filter(strict, loop):
            q, value = succ[x]
            assert value*w[vertex(q, value)] <= R
    return {"weights": list(w.values()), "modulus": M, "nodes": L,
            "max_strict": str(lam), "C": C, "box": box, "tight": lifted,
            "strict_cycles": mixed, "stop_at_most": stop, "all_hit_target": not lifted and all(
                any(n <= stop for p, n in c) for c in mixed)}


def estimates():
    def log_interval(a):
        u = F(a-1, a+1)
        lo = sum(2*u**i/i for i in range(1, 240, 2))
        return lo, lo+2*u**241/(241*(1-u*u))

    l3, h3 = log_interval(3)
    l2, h2 = log_interval(2)
    low, high = l3/h2, h3/l2
    K = 10**12
    m, N = 157337933342942527, 99269183511505125
    assert gcd(m, N) == 1 and K < N < 2**59
    assert max(abs(N*s - m) for s in [low, high]) < F(1, 2*K)
    assert F(7, 5)*30**5*23*4 < 10**10
    assert F(8, 3)**30 > 2*K and K//2 > 31*10**10
    for k in range(1, 64):
        r = (3**k).bit_length()-k
        assert (2**(k+r)-3**k)*(2 if k == 1 else 1) >= 2**r
    return {"K": K, "m": m, "N": N, "checked_small_k": 63,
            "log_series_terms": 120}


def schedule(a, k, r):
    return [(((p+1) % (k+r), a if p < k else 1, 0),
             ((p+1) % (k+r), 1, 1)) for p in range(k+r)]


def verify_blocks():
    cases = checked = 0
    fixed = []
    for a in range(3, 26, 2):
        for k in range(1, 11):
            for extra in (0, 1):
                r = (a**k).bit_length()-k+extra
                rules = schedule(a, k, r)
                cases += 1
                gap = 2**(k+r)-a**k
                high = (2**r-1)//gap
                low = 2 if k == 1 else 1
                xs = [2**k*t for t in range(low, high+1)]
                if xs:
                    fixed.append([a, k, r, xs])
                assert not (xs and (extra or a == 3))
                for x in set(range(3, 1027)) | set(xs) | {2**k * max(2, high+1)}:
                    p, y = 0, x
                    for j in range(k+r):
                        q, z = step(rules, p, y)
                        if j < k:
                            n = y-1
                            assert z-1 == (n//2 if n % 2 == 0 else (a*n+a-2)//2)
                        else:
                            assert z-1 == (y-1)//2
                        p, y = q, z
                        if y < 3:
                            break
                    assert y <= x and ((y == x) == (x in xs))
                    checked += 1
                for t in (3, 13):
                    y, p = t*2**(10*(k+r)), 0
                    for j in range(1, 11):
                        for _ in rules:
                            assert y >= 3 and y % 2 == 0
                            p, y = step(rules, p, y)
                        assert p == 0 and y == t*a**(k*j)*2**((10-j)*(k+r))
    return {"programs": cases, "seed_tests": checked, "exceptional": fixed}


def first_descents():
    checked = hits = 0
    for k in range(1, 257):
        r = (3**k).bit_length()-k
        t0 = pow(3**k, -1, 2**r)
        for t in {1, 3, 5, t0, t0+2**r, t0+2**(r+1)}:
            n = 2**k*t-1
            if n == 1:
                continue
            x = n
            for _ in range(k):
                assert x % 2 == 1 and x >= n
                x = (3*x+1)//2
            assert x == 3**k*t-1
            first = None
            j = 0
            while x % 2 == 0:
                x //= 2
                j += 1
                if x < n and first is None:
                    first = j
            assert first == (r if t % 2**r == t0 else None)
            checked += 1
            hits += first is not None
    return {"seeds": checked, "max_k": 256, "descents": hits}


def data():
    outcomes = {}
    for a, b, m, expected in ((2, 1, 0, False), (2, 2, 0, True),
                               (2, 3, 0, False), (4, 2, 1, False),
                               (4, 4, 2, True)):
        rules = [((0, 1, 0), (0, a, b))]
        if m:
            assert analyze(rules)["expanding_graph_cycle"]
        item = analyze(rules, m)
        assert item["all_hit_target"] == expected
        outcomes[f"odd_{a}z+{b}_depth_{m}"] = item
    for k in range(1, 4):
        r = (3**k).bit_length()-k
        item = analyze(schedule(3, k, r), stop=2)
        assert item["all_hit_target"]
        outcomes[f"shifted_3_{k}_{r}"] = item
    return {"log_certificate": estimates(), "examples": outcomes, "resets": verify_blocks(),
            "classical": first_descents()}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    path = Path(__file__).with_name("results.json")
    raw = (json.dumps(data(), sort_keys=True, indent=2) + "\n").encode()
    if parser.parse_args().write:
        path.write_bytes(raw)
    assert raw == path.read_bytes()
    print("Affine checks passed")
