"""Exact bounded backward search on full mirror-sum rows, not just outer pairs.

Run python -B -m research.credit_reverse --max-width 8
"""
import argparse
from collections import Counter
from functools import lru_cache
from research.energy_tail import pairs, step


def cost(v):
    return (v-4)*(v-5)


def gap(p):
    return sum(cost(v)-20 for v in p)


def image(p):
    """A mirror-sum row determines the entire next integer."""
    value = 0
    for v in p:
        value = 10*value + v
    return value


def phase_seed(p):
    """Find a positive representative divisible by 11 and coprime to 3, if any."""
    if sum(p) % 6 == 0:
        return None
    m, odd = divmod(len(p), 2)
    if odd and p[m] % 2:
        return None
    # Alternating digit sum from the high end. Store one split per residue.
    candidates = {0: ""}
    for i in range(m):
        v = p[i]
        new = {}
        for a in range(max(int(i == 0), v-9), min(9, v)+1):
            contribution = (-1)**i * (v if odd else 2*a-v)
            for residue, prefix in candidates.items():
                new[(residue+contribution) % 11] = prefix+str(a)
        candidates = new
    center = p[m]//2 if odd else 0
    high = candidates.get((-(-1)**m * center) % 11)
    if high is None:
        return None
    low = ''.join(str(p[i]-int(high[i])) for i in reversed(range(m)))
    n = int(high + (str(center) if odd else '') + low)
    return n if n > 0 else None


def low_rows(width, stats):
    """Enumerate all low targets. Charge a pair twice and the center once."""
    def visit(k, half, remaining):
        if 2*k >= width:
            stats["low"] += 1
            yield half + half[:width//2][::-1]
            return
        center = 2*k+1 == width
        choices = range(2 if k == 0 else 0, 19, 2) if center else range(int(k == 0), 19)
        for v in choices:
            charge = cost(v) * (1 if center else 2)
            if charge > remaining:
                stats["pruned_prefixes"] += 1
                continue
            yield from visit(k+1, half+(v,), remaining-charge)
    yield from visit(0, (), 20*width)


def parents(target):
    """All canonical predecessor rows. The final equality enforces center alignment."""
    for growth in (0, 1):
        length = len(target)-growth
        if length < 1:
            continue
        def visit(i, a, b, pending, half):
            if i*2 >= length:
                p = half + half[:length//2][::-1]
                if tuple(pairs(image(p))) == target:
                    yield p
                return
            # q is the mirror sum. f is next low carry, e previous high carry.
            for f in (0, 1):
                for e in (0, 1):
                    if growth:
                        q = target[i] - pending + 10*f - a
                    else:
                        q, rem = divmod(target[i] + 10*(f+b) - a-e, 2)
                        if rem:
                            continue
                    if q < int(i == 0) or q > 18:
                        continue
                    if (q+a)//10 != f or (q+e)//10 != b:
                        continue
                    if 2*i+1 == length and (q%2 or f != b or e != a):
                        continue
                    if 2*i+2 == length and f != e:
                        continue
                    yield from visit(i+1, f, e, (q+e)%10, half+(q,))
        yield from visit(0, 0, growth, 1, ())


def census(width):
    stats = Counter()
    @lru_cache(None)
    def history(p):
        best = (0, 0)
        for q in parents(p):
            stats["arcs"] += 1
            if gap(q) <= 0 or sum(q) % 6 == 0:
                continue
            seed = phase_seed(q)
            if seed is None:
                continue
            depth, oldest = history(q)
            best = max(best, (depth+1, oldest or seed))
        return best
    longest = (0, 0)
    hist = Counter()
    for p in low_rows(width, stats):
        if phase_seed(p) is None:
            continue
        stats["phase"] += 1
        best = history(p)
        hist[best[0]] += 1
        longest = max(longest, best)
    d, n = longest
    if d:
        x = n
        for _ in range(d):
            assert x%11 == 0 and x%3 and gap(pairs(x)) > 0
            x = step(x)
        assert len(str(x)) == width and gap(pairs(x)) <= 0
    stats["positive_parent"] = stats["phase"]-hist[0]
    stats["ranked"] = history.cache_info().currsize
    history.cache_clear()
    return dict(width=width, **stats, depth=d, seed=n, final=x if d else None)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--max-width", type=int, default=8)
    args = parser.parse_args()
    for w in range(3, args.max_width+1):
        print(census(w), flush=True)
