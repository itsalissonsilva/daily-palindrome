"""Synchronized reverse scans of entire folded rows. No independence between steps."""
from collections import defaultdict
from research.credit_reverse import gap
from research.energy_tail import step, pairs, inverse_stops, moments, local_bounds

LONG = 1012162441407446053213140909072930257677066285672601406317350703216166592570676862028280909141302351644694244161219
MOMENT = 1012162441407446053213140909072930257677068662276105360834538056236169215570676862028280909141302351644694244161219


def extend(state, z, i):
    """Given one target sum z, emit each compatible parent sum and new boundary."""
    n, a, b, pending = state
    growth = pending >= 0
    if 2*i >= n:
        # Even input plus growth leaves the middle output digit to check.
        if 2*i == n and growth and z != 2*pending:
            return
        yield -1, (n,0,0,-1)
        return
    for f in (0,1):
        for e in (0,1):
            if growth:
                q = z - pending + 10*f - a
            else:
                q, rem = divmod(z + 10*(f+b) - a-e, 2)
                if rem:
                    continue
            if not int(i == 0) <= q <= 18:
                continue
            if (q+a)//10 != f or (q+e)//10 != b:
                continue
            if 2*i+1 == n and (q%2 or f != b or e != a):
                continue
            if 2*i+2 == n and f != e:
                continue
            yield q, (n,f,e,(q+e)%10 if growth else -1)


def count_chains(target, depth, cap=100000):
    """Return exact counts of distinct folded ancestors, before residue or positivity tests.

    An empty frontier is conclusive. A resource limit raises an exception.
    """
    if depth < 1 or not target or target != target[::-1] or not target[0]:
        raise ValueError("expected positive depth and a symmetric canonical row")
    if any(q < 0 or q > 18 for q in target) or (len(target)%2 and target[len(target)//2]%2):
        raise ValueError("invalid mirror sum")
    levels = {():1}
    peak = 1
    for i in range((len(target)+1)//2):
        following = defaultdict(int)

        def propagate(stack, j, z, width, result, count):
            if j == depth:
                following[result] += count
                if len(following) > cap:
                    raise RuntimeError(("inconclusive state cap", i, cap))
                return
            if i == 0:
                choices = [(width,0,0,-1)]
                if width > 1:
                    choices.append((width-1,0,1,1))
            else:
                choices = [stack[j]]
            for state in choices:
                for q, updated in extend(state, z, i):
                    propagate(stack, j+1, q, updated[0], result+(updated,), count)

        for stack, count in levels.items():
            propagate(stack, 0, target[i], len(target), (), count)
        if not following:
            return (0, i, peak)
        levels = following
        peak = max(peak, len(levels))
    return sum(levels.values()), None, peak


def controls():
    anchor = 196
    for _ in range(260):
        anchor = step(anchor)
    assert gap(pairs(anchor)) == -4
    rows = []
    for alt, stop, edges, bound, loss, control, cutoff in [
        (LONG,243,52,-396,-168,3948,2),
        (MOMENT,188,42,-218,-22,4088,4),
    ]:
        x,z = anchor,alt
        assert None not in inverse_stops(z).values()
        for j in range(stop+1):
            assert len(str(x)) == len(str(z)) and x%99 == z%99
            if j <= 1:
                assert str(x)[:edges] == str(z)[:edges] and str(x)[-edges:] == str(z)[-edges:]
                if alt == MOMENT:
                    assert moments(x) == moments(z)
            if alt == LONG:
                assert str(x)[:12] == str(z)[:12] and str(x)[-12:] == str(z)[-12:]
            if j:
                assert gap(pairs(x)) > 0
                if j < stop:
                    assert gap(pairs(z)) > 0
                if j < stop-1:
                    assert min(local_bounds(pairs(z))) > 0
                elif j == stop-1:
                    assert min(local_bounds(pairs(z))) == bound
                else:
                    assert (gap(pairs(z)), gap(pairs(x))) == (loss,control)
            x,z = step(x),step(z)
        chain = [count_chains(pairs(alt), d) for d in range(1,cutoff+1)]
        assert all(v[0] for v in chain[:-1]) and chain[-1][0] == 0
        rows.append((stop,chain))
    real = [count_chains(pairs(anchor), d) for d in range(1,5)]
    assert all(v[0] for v in real)
    return rows,real


def earlier_controls():
    """Real shared additions before the anchor, with no claimed link to seed 196."""
    results = []
    for start, initial, end, matched, deficit in (
            (160, 8863089567973934661556117677154015675834917776115660574293797660903578, 312, 7, -602),
            (248, 5022971145531413197203726469524581949725032140226338455317778220411315170491864150746173918023141245520703194, 457, 18, -414)):
        x, z = 196, initial
        for _ in range(start):
            x = step(x)
        first_bad_estimate = None
        for t in range(start, end+1):
            a,b = str(x),str(z)
            assert len(a) == len(b) and x%99 == z%99
            assert a[:matched] == b[:matched] and a[-matched:] == b[-matched:]
            assert (gap(pairs(z)) <= 0) == (t in (260,end))
            if t >= 261:
                assert gap(pairs(x)) > 0 and 2*len(b)+29 <= t <= 4*len(b)-199
                if min(local_bounds(pairs(z))) <= 0 and first_bad_estimate is None:
                    first_bad_estimate = t
            if t == end:
                assert gap(pairs(z)) == deficit and first_bad_estimate == t-1
                results.append((start, end, len(b), deficit, gap(pairs(x))))
            x,z = step(x),step(z)
    return results


if __name__ == "__main__":
    print(controls())
    print(earlier_controls())
