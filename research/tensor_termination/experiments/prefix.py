"""Classify positive residue maps obtained by replacing the low digit of n-1."""
from collections import Counter
from functools import cache
from itertools import product
from math import comb
from certificates.blocks import verify, require


def digits(x, q):
    out = []
    while x:
        x, d = divmod(x, q)
        out.append(d)
    return tuple(out)


def value(w, q):
    n = 0
    for d in reversed(w):
        n = q*n + d
    return n


def affine(rules):
    """Convert from x=n-1=qm+d to the ordinary residue classes of n."""
    q = len(rules)
    pairs = [(q**len(w), 1+value(w, q)) for w in rules]
    a, b = pairs.pop()
    return ((a, b-a), *pairs)


def apply(n, table):
    m, r = divmod(n, len(table))
    a, b = table[r]
    return a*m + b


def analysis(rules):
    """Cost with a nonzero tail, and first passage without that tail."""
    q = len(rules)
    w, h = {}, {}
    for _ in range(q):
        for d, s in enumerate(rules):
            if d in w or not all(i in w for i in s):
                continue
            w[d] = 1 + sum(w[i] for i in s)
            core = digits(value(s, q), q)
            h[d] = 1 + (sum(w[i] for i in core[:-1]) + h[core[-1]] if core else 0)
    bad = set(range(q)) - w.keys()
    require(0 not in bad and not rules[0], "zero must pop")
    require(all(any(i in bad for i in rules[d]) for d in bad), "invalid trap")
    require(all(w[d] == 1 + sum(w[i] for i in rules[d]) for d in w), "invalid rank")
    return w, h, bad


def first_hit(s, w, h):
    if any(d not in w for d in s):
        return None
    return sum(w[d] for d in s[:-1]) + h[s[-1]] if s else 0


def certificate(rules, d, bad):
    """From a recurrent bad head obtain the pieces before the first return."""
    prefix = (d,)
    phases = []
    while True:
        phases.append(prefix)
        prefix = rules[prefix[0]] + prefix[1:]
        require(any(i in bad for i in prefix), "lost bad digit")
        if prefix[0] == d:
            return phases, prefix[1:]


def classify(rules, check_blocks=True):
    table = affine(rules)
    q = len(rules)
    w, h, bad = analysis(rules)
    if not bad:
        return "universal", 2 if w == h else 3, 0
    succ = {d: next(c for c in rules[d] if c in bad) for d in bad}
    recurrent = set(bad)
    for _ in range(q):
        recurrent = {succ[d] for d in recurrent}
    cycle = escape = False
    checked = 0
    while recurrent:
        d = min(recurrent)
        i = d
        while i in recurrent:
            recurrent.remove(i)
            i = succ[i]
        phases, v = certificate(rules, d, bad)
        cycle |= not any(v)
        escape |= bool(v)
        if check_blocks:
            if v:
                # A nonzero high digit keeps even a growing run of zeros visible.
                templates = [[((1,), False), (v[::-1], True), (p[::-1], False)]
                             for p in phases]
                verify(q, templates, start=1+d+q, affine=table, offset=1)
                checked += 1
            if not any(v):
                templates = [[(digits(value(p, q), q)[::-1], False)] for p in phases]
                verify(q, templates, start=1+d, affine=table, offset=1)
                checked += 1
    require(cycle or escape, "missing witness")
    return ("both" if cycle and escape else "cycle" if cycle else "escape"), None, checked


def grid(q, k):
    choices = [s for i in range(k+1) for s in product(range(q), repeat=i)]
    # The final residue requires beta_0 >= 0, so its word is all q-1.
    tail = [(q-1,)*i for i in range(k+1)]
    for mid in product(choices, repeat=q-2):
        for final in tail:
            yield ((), *mid, final)


@cache
def universal_count(active, sinks, k, exact_rank_two=False):
    """Inclusion-exclusion on active digits that refer only to known sinks."""
    if not active:
        return 1
    choices = sinks**k if exact_rank_two else sum(sinks**j for j in range(k+1))
    return sum((-1)**(j+1) * comb(active, j) * choices**j *
               universal_count(active-j, sinks+j, k, exact_rank_two)
               for j in range(1, active+1))


def survey(q, k=2):
    counts, ranks, growing, checked = Counter(), Counter(), 0, 0
    starts = 0
    longest = 0
    for rules in grid(q, k):
        table = affine(rules)
        status, rank, ncert = classify(rules)
        counts[status] += 1
        checked += ncert
        w, h, bad = analysis(rules)
        if rank:
            ranks[rank] += 1
            growing += int(max(map(len, rules)) > 1)
        for n in range(1, 65):
            starts += 1
            s = digits(n-1, q)
            y = apply(n, table)
            require(y == 1 + value(rules[s[0]] + s[1:], q) if s else y == 1,
                    "coefficient conversion")
            t = first_hit(s, w, h)
            if t is None:
                require(any(d in bad for d in digits(y-1, q)), "trap")
            else:
                longest = max(longest, t)
                x = n
                for _ in range(t):
                    require(x != 1, "early termination")
                    x = apply(x, table)
                require(x == 1, "late termination")
    require(sum(counts.values()) == (k+1)*sum(q**i for i in range(k+1))**(q-2),
            "grid cardinality")
    require(counts["universal"] == universal_count(q-2, 2, k), "universal count")
    require(ranks[2] == universal_count(q-2, 2, k, True), "rank-two count")
    require(growing == counts["universal"] - universal_count(q-2, 2, 1), "expansion")
    return {"q": q, "max_word": k, "maps": sum(counts.values()), "statuses": dict(counts),
            "universal_with_expansion": growing, "first_passage_ranks": dict(ranks),
            "checked_templates": checked, "tested_starts_1_to_64": starts,
            "max_finite_hit_in_sample": longest}


def examples():
    result = {}
    for name, word in (("universal", (2, 2)), ("cycle", (2, 1)),
                       ("escape", (1, 2)), ("both", (1, 0))):
        rules = ((), word, (), ())
        table = affine(rules)
        require(classify(rules)[0] == name, "case distinction")
        paths = []
        for n in (2, 6):
            path = [n]
            for _ in range(6):
                if path[-1] == 1:
                    break
                path.append(apply(path[-1], table))
            paths.append(path)
        result[name] = {"low_first_rule_1": word, "coefficients": table, "paths": paths}
    return result
