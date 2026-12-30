"""Finite checks for the five renewal milestones. No tail extrapolation."""
from itertools import product

from research.box_renewal import column, history, run, slack
from research.credit_reverse import cost
from research.energy_tail import pairs, step
from research.transfer_control import orbit


# Endpoint, two starts in the low half. Reflect each band in the high half.
PLACEMENTS = ((274, 21, 56), (290, 42, 55), (382, 30, 56), (406, 16, 34),
              (545, 27, 86), (579, 47, 79), (919, 67, 137))


def placements():
    records = []
    for t, a, b in PLACEMENTS:
        d = min(t - 260, (t + 199) // 89)
        n = orbit(t - d)
        w = len(str(n))
        k = w // 40
        assert k > 0 and b - a - k >= w // 12
        rows = history(n, 2*d, [(a, a+k), (b, b+k)])
        assert len(rows) == 2*d + 1
        for p in rows:
            actual = pairs(n)
            assert len(actual) == len(p) and all(l <= q <= h for (l,h),q in zip(p,actual))
            n = step(n)
        margins = list(map(slack, rows))
        assert min(margins) > 0
        records.append((t, d, w, k, a, b, min(margins[:d+1]), min(margins[d:])))
    return records


def local_cut(rows):
    """Two additions with independent incoming low bits at column 329."""
    x, y, z = rows[-3:]
    assert (len(x), len(y), len(z)) == (882, 882, 883)
    assert x[329:333] == [(4,15), (8,9), (7,7), (8,8)]
    assert y[332] == (17,17)
    assert z[330:333] == [(0,18), (4,15), (13,14)]
    minima = {}
    for q, r, a, b in product(range(4,16), (8,9), range(2), range(2)):
        i, low = divmod(q+a, 10)
        j, mid = divmod(r+i, 10)
        s, u, v = low + q%10, mid + r, 14 + j
        k = (s+b)//10
        assert min(u,v) >= 9
        triple = ((u+k)%10 + (s+1)%10, (v+(u+k)//10)%10 + (u+1)%10, 8 + (v+1)%10)
        assert all(l <= p <= h for (l,h),p in zip(z[330:333],triple))
        fee = sum(map(cost, triple))
        minima[r,u] = min(minima.get((r,u),fee),fee)
    base = slack(z[330:333]) + 60
    improved = slack(z) + 2*(min(minima.values()) - base)
    assert base == 72 and improved == 12
    return sorted((r,u,m) for (r,u),m in minima.items()), improved


def review(task):
    if task == "decimal_box_window":
        best, events = run(2116)
        assert best == (172,2101) and events[2073][0] == 1856
        assert events["first_loss_of_bound"] == 2116
        return 116, "interval rows", dict(minimum=172, last=2115, free_digits=84)
    if task == "decimal_arbitrary_mask":
        records = placements()
        return len(records), "two-window placements", dict(placements=records)
    if task == "decimal_layered_exclusion":
        from research.graft_frontiers import check
        records = check()
        return len(records), "excluded grafts", dict(exclusions=records)
    if task == "decimal_no_hull_renewal":
        count = 0
        for l in range(19):
            for h in range(l,19):
                for c in ((0,0), (0,1), (1,1)):
                    _, (a,b) = column((l,h),c)
                    assert b-a >= min(9,h-l)
                    count += 1
        return count, "column and carry intervals", dict(energy_failure_implied=False)
    if task == "decimal_renewal_cover":
        from research.branched_renewal import run as branches
        from research.interval_escape import escape
        rows = history(orbit(2000), 155, [(208,250)])
        assert len(rows) == 156 and escape()%99 == 22
        values, bound = local_cut(rows[:117])
        assert min(map(slack,rows[117:-1])) > 0 and slack(rows[-1]) == -3044
        trials = branches(8,2155)
        assert trials[2116][0] == 428 and trials[2155][0] == -2124
        return 96, "local assignments", dict(minima=values, repaired=bound,
                    cover_proved=False, tail_open=True, next_deficit=2155)
    raise ValueError(task)


if __name__ == "__main__":
    for name in ("box_window", "arbitrary_mask", "layered_exclusion",
                 "no_hull_renewal", "renewal_cover"):
        print(name, review("decimal_" + name), flush=True)
