"""Energy and backward-reachability controls. Standard library for daily gates."""
from itertools import product
from research.prefix_replay import forward
from research.energy_tail import (step, pairs, moments, local_bounds, inverse_stops,
                                  check_predecessors, triple_collision, collision, lifted_collision)


def gap(n):
    s, q = moments(n)
    return q - 9*s


def guards(n):
    return gap(n) > 0 and min(local_bounds(pairs(n))) > 0


def short_loss():
    n = 139997
    data = []
    for j in range(9):
        g = gap(n)
        b, c = local_bounds(pairs(n))
        if n % 99 != (11 * 2**j) % 99 or str(n) == str(n)[::-1]:
            raise ValueError("phase or early hit", j, n)
        if j < 7 and min(g, b, c) <= 0:
            raise ValueError("early loss", j)
        data.append((n, g, b, c))
        n = step(n)
    if data[-2:] != [(901031098, 222, 112, -80), (1791161207, -56, 476, 210)]:
        raise ValueError(data)
    return data


def protection(p, k):
    """Worst-case excess over 10(L+1) from k folded columns and both carries."""
    if not 0 < 2*k <= len(p):
        raise ValueError("overlapping exterior")
    def credit(u):
        projected, _ = forward(p[:k], u)
        return sum((v-4)*(v-5) for v in projected)
    return min(credit(0), credit(1)) - 10*(len(p)+1)


def check_task(task):
    if task == "decimal_energy_history_obstruction":
        triple_collision()
        collision()
        return 2, "paired comparisons"
    if task == "decimal_energy_inverse":
        check_predecessors()
        return 3, "rejected comparison seeds"
    if task == "decimal_energy_guard_loss":
        lifted_collision()
        return len(short_loss()), "linked states"
    if task == "decimal_energy_exterior":
        n = 196
        for t in range(1000):
            if t >= 260:
                p = pairs(n)
                bound = protection(p, 9*len(p)//20)
                if bound <= 0 or gap(step(n)) < 2*bound:
                    raise ValueError(("exterior bound", t, bound))
            n = step(n)
        return 740, "finite exterior tests"
    raise ValueError(task)


def exterior_scan(stop):
    """Check t=260,...,stop-1, limiting both scans to 45 percent of the width."""
    import numpy as np
    indexes = np.arange(stop+5, dtype=np.int32)
    d = np.array([6,9,1], dtype=np.int16)
    def scan(p, start):
        last = np.maximum.accumulate(np.where(p == 9, 0, indexes[1:len(p)+1]))
        c = np.empty(len(p)+1, dtype=np.int16)
        c[0] = start
        c[1:] = (p >= 10)
        c[1:] = c[last]
        return p + c[:-1] - 10*c[1:], int(c[-1])
    worst = None
    for t in range(stop):
        p = d+d[::-1]
        low, overflow = scan(p, 0)
        d = np.append(low, np.int16(1)) if overflow else low
        if t < 260:
            continue
        k = 9*len(p)//20
        options = []
        for u in (0,1):
            high, carry = scan(p[:k][::-1], u)
            high = high[::-1]
            if carry:
                high = np.concatenate((np.array([1], dtype=np.int16), high[:-1]))
            q = low[:k] + high
            options.append(int(((q-4)*(q-5)).sum()) - 10*(len(p)+1))
        margin = min(options)
        if t < 1000:
            assert margin == protection(p.tolist(), k)
        out = d+d[::-1]
        assert 0 < 2*margin <= int((out*(out-9)).sum())
        if worst is None or margin*worst[1] < worst[3]*len(p):
            worst = (t, len(p), k, margin)
    return worst


def scaled(a, h, start, end, expected_bound, expected_loss):
    """Compare a real orbit segment and a different, exactly linked trajectory.

    Use low-digit-first arrays. Preserve both ends. Repair the phase by replacing
    two central digits using the inverse of 10^i modulo 99.
    """
    import numpy as np
    from research.energy_tail import choices, cost
    length = 14*a + 2*h
    indexes = np.arange(length+end+5, dtype=np.int32)

    def add(d):
        p = d + d[::-1]
        last = np.maximum.accumulate(np.where(p == 9, 0, indexes[1:len(p)+1]))
        c = np.zeros(len(p)+1, dtype=np.int16)
        c[1:] = (p >= 10)
        c[1:] = c[last]
        y = p + c[:-1] - 10*c[1:]
        if c[-1]:
            y = np.append(y, np.int16(1))
        return p, y

    def mod99(d):
        return (int(d[::2].sum())+10*int(d[1::2].sum())) % 99

    def gap_array(p):
        return int((p*(p-9)).sum())

    opts = [choices(i, 0) for i in range(19)] + [choices(i, 9) for i in range(19)]
    lut = np.array([[min(cost(i,j) for i,j in product(u,v)) for v in opts]
                    for u in opts], dtype=np.int16)

    def bounds(p):
        code = np.empty(len(p)+1, dtype=np.int16)
        code[0], code[-1] = p[0] % 10, 1
        code[1:-1] = np.where(p[:-1] == 9, 19+p[1:], (p[1:]+(p[:-1]>=10))%10)
        return tuple(int(lut[w,w[::-1]].sum()) for w in (code[:-1], code))

    x = np.array([6,9,1], dtype=np.int16)
    for _ in range(start):
        x = add(x)[1]
    assert len(x) == length
    z = x.copy()
    z[h:length-h] = 9
    z[h+a:length-h-a] = 3
    mid = length//2
    z[mid:mid+2] = 0
    adjust = (mod99(x)-mod99(z))*pow(10, -mid, 99) % 99
    z[mid:mid+2] = [adjust%10,adjust//10]
    first_bound = first_loss = None
    least = length
    for j in range(end+1):
        assert len(z) == len(x) and mod99(z) == mod99(x)
        assert not np.array_equal(z, z[::-1])
        assert mod99(z) % 11 == 0 and mod99(z) % 9 == (196*pow(2,start+j,9)) % 9
        # Fixed, mirrored cuts for the arbitrary-width construction. Both
        # neighbourhoods stay constant despite changing total width.
        for cut, value in [(h+7*a//10, 9), (h+4*a, 6 if j % 2 else 3)]:
            for row in (z, z[::-1]):
                assert (row[cut-4:cut+5] == value).all()
        indices = np.flatnonzero(z != x)
        assert len(indices)
        least = min(least, int(indices[0]), len(z)-1-int(indices[-1]))
        px, xn = add(x)
        pz, zn = add(z)
        b = bounds(pz)
        assert min(bounds(px)) > 0 and gap_array(px) > 0
        if min(b) <= 0 and first_bound is None:
            first_bound = (j, *b)
        if gap_array(pz) <= 0 and first_loss is None:
            first_loss = (j, gap_array(pz), gap_array(px))
        x,z = xn,zn
    assert first_bound == expected_bound and first_loss == expected_loss
    return dict(start=start, width=length, adjustment=adjust, matched_end_digits=least,
                first_bound=first_bound, first_loss=first_loss)


if __name__ == "__main__":
    import sys
    print(short_loss(), flush=True)
    print(scaled(145,56,5131,130,(129,2492,-3088),(130,-2684,32424)), flush=True)
    if "--long" in sys.argv:
        print(scaled(1800,576,63387,1784,(1641,62948,-3306),(1784,-1632,472064)), flush=True)
    if "--exterior" in sys.argv:
        print("Worst normalized half-margin (t,L,k,margin)", exterior_scan(100000))
