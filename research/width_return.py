"""Direct integer controls for the width induction and its exact endpoint test."""
from collections import Counter
from functools import lru_cache
from research.first_depth import step, row
from research.periodic_collision import actual, verify_table


def reverse(x):
    return int(str(x)[::-1])


def carry_word(x):
    word = 0
    c = 0
    for u in row(x):
        c = (u+c)//10
        word = 10*word+c
    return word


def cost(x):
    y = step(x)
    g = len(str(y))-len(str(x))
    b = carry_word(x)
    if 10*reverse(y)+99*10**g*b != 10**(g+1)*y or (b == 0) != (max(row(x)) < 10):
        raise ArithmeticError(x)
    return g


def endpoint(x, z, k=None):
    """No intermediate orbit is supplied. Outside the unit phases pass k explicitly."""
    if k is None:
        candidates = [j for j in range(5) if z % 9 == x*2**(1+j) % 9]
        if len(candidates) != 1:
            raise ValueError("The phase does not specify a unique length")
        k = candidates[0]
    if not 0 <= k <= 4:
        raise ValueError(k)
    if not k:
        return True, 0
    d = k-1
    m, r = divmod(10*((1 << d)*step(step(x))-z), 99)
    if r or m < 0:
        raise ArithmeticError("invalid quotient")
    mask = 0
    for digit in map(int, str(m)):
        if digit >= 1 << d:
            raise ArithmeticError("out-of-range digit")
        mask |= digit
    return z > reverse(z) and mask == (1 << d)-1, m


def block(x):
    y = step(x)
    if len(str(y)) != len(str(x))+1:
        raise ValueError("expected pre-growth checkpoint")
    masks = []
    while True:
        nxt = step(y)
        if len(str(nxt)) > len(str(y)):
            break
        masks.append(carry_word(y))
        y = nxt
    k = len(masks)
    good, m = endpoint(x, y, k)
    if good != all(masks):
        raise ArithmeticError("uncovered carry", x, y, masks)
    want = 0
    for mask in masks[:-1]:
        want = 2*want+mask
    if want != m or (k and 10*(y-reverse(y)) != 99*masks[-1]):
        raise ArithmeticError("wrong trace", x)
    return y, masks


@lru_cache(None)
def survey(limit=50000):
    growth = 0
    counts, failures = Counter(), Counter()
    for x in range(1, limit+1):
        growth += cost(x)
        if len(str(step(x))) > len(str(x)):
            _, masks = block(x)
            counts[len(masks)] += 1
            if not all(masks):
                failures[len(masks)] += 1
    return growth, [counts[i] for i in range(5)], [failures[i] for i in range(5)]


@lru_cache(None)
def orbit(stop=900):
    """Check every width 3 through stop-1, using only the actual 196 trajectory."""
    x = step(196)
    timing = Counter()
    separate = []
    for w in range(3, stop):
        z, traces = block(x)
        k = len(traces)
        if len(str(x)) != w or not endpoint(x, z)[0] or not all(traces):
            raise ArithmeticError(w)
        timing[k] += 1
        # A stronger conjecture asks for a single column carrying in every stay.
        if k and not any(all(c == "1" for c in column)
                         for column in zip(*(str(t).zfill(w+1) for t in traces))):
            separate.append(w)
        x = z
    return [timing[k] for k in range(5)], separate


def review(task):
    if task in ("decimal_reverse_cost", "decimal_endpoint_test"):
        growth, counts, failures = survey()
        if task == "decimal_reverse_cost":
            return 50000, "positive inputs", dict(growth=growth)
        return growth, "pre-growth inputs", dict(stays=counts, unsafe=failures)
    if task in ("decimal_width_return", "decimal_width_clock"):
        timing, separate = orbit()
        return sum(timing), "196 width transitions", dict(stays=timing, separate=separate)
    if task == "decimal_width_induction":
        verify_table()
        _, vectors, records = actual()
        return len(records), "matched observations", dict(profile=vectors, comparisons=records,
            conditional=True)
    raise ValueError(task)


if __name__ == "__main__":
    print("Growth count, blocks and unsafe intervals by k", survey())
    print("196 blocks by k and widths without a common carrying column", orbit())
