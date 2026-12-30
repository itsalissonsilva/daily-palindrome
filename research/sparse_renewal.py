"""Test the sparse-renewal condition. Late probes use overlapping certificates."""
import argparse
from research.credit_blocks import common
from research.credit_reverse import cost, gap
from research.energy_tail import pairs, step


def horizon(t):
    return (t+199)//88


def need(t):
    return min(t-260, (t+199)//89)


def probe(p, t, delay=None):
    """Return the first unpaid offset, or 0 on complete coverage."""
    w = p[:9*len(p)//20]
    limit = horizon(t) if delay is None else delay
    for j in range(1,limit+1):
        if not w:
            return j
        w = common(w)
        if sum(map(cost,w)) <= 10*(len(p)+j):
            return j
    return 0


def scalar(start, x, stop):
    """Probe every starting index from 260 until stop exclusive."""
    misses, first, low = [], None, None
    for t in range(start, stop):
        if t >= 260:
            p = pairs(x)
            if t > 260 and gap(p) <= 0 and low is None:
                low = t
            j = probe(p,t)
            if j:
                misses.append((t,j))
            if first is None and len(misses) >= need(t+1):
                first = t+1
        x = step(x)
    if gap(pairs(x)) <= 0 and low is None:
        low = stop
    return misses, first, low, x


def controls():
    results = []
    for start, x, stop in (
        (160,8863089567973934661556117677154015675834917776115660574293797660903578,312),
        (248,5022971145531413197203726469524581949725032140226338455317778220411315170491864150746173918023141245520703194,457)):
        misses, first, low, _ = scalar(start,x,stop)
        assert low == stop and first is not None and first <= stop
        failed = dict(misses)
        assert all(j in failed for j in range(stop-need(stop),stop))
        results.append((start,low,first,misses))
    return results


def late(x, t, stop):
    """Each batch from t certifies offsets through the final probe's horizon.
    Inherited suffixes are valid proofs using the actual intermediate prefix.
    Stop at the first unpaid offset and retry from the first uncovered probe.
    """
    import numpy as np
    idx = np.arange(2*stop+100,dtype=np.int32)

    def scan(p, initial):
        last = np.maximum.accumulate(np.where(p == 9, 0, idx[1:len(p)+1]))
        c = np.empty(len(p)+1,dtype=np.int16)
        c[0] = initial
        c[1:] = p >= 10
        c[1:] = c[last]
        return p+c[:-1]-10*c[1:], int(c[-1])

    def project(p):
        low = scan(p,0)[0]
        def option(b):
            h, grow = scan(p[::-1],b)
            if grow:
                return low + np.concatenate((np.array([1],dtype=np.int16),h[:0:-1]))
            return low + h[::-1]
        a,b = option(0),option(1)
        dif = np.flatnonzero(a != b)
        return a[:dif[0]] if dif.size else a

    n = np.array([int(v) for v in str(x)[::-1]],dtype=np.int16)
    failed, batches, work = [], 0, 0
    while t < stop:
        batches += 1
        limit = min(stop-1,t+t//42)
        width = len(n)
        k = width*9//20
        w = n[:k]+n[::-1][:k]
        paid = t
        for j in range(1,limit-t+horizon(limit)+1):
            work += 1
            if not len(w):
                break
            w = project(w)
            if int(((w-4)*(w-5)).sum()) <= 10*(width+j):
                break
            paid += 1
        if paid < t+horizon(t):
            failed.append((t,paid-t+1))
            limit = t
        else:
            while limit+horizon(limit) > paid:
                limit -= 1
        for _ in range(t,limit+1):
            n,g = scan(n+n[::-1],0)
            if g:
                n = np.append(n,np.int16(1))
        t = limit+1
    return failed,batches,work,len(n)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--stop",type=int,default=2000)
    stop = parser.parse_args().stop
    if stop < 261:
        parser.error("stop must be at least 261")
    print("comparison paths",controls(),flush=True)
    failed, first, low, x = scalar(0,196,min(2000,stop))
    print("early failures, threshold, actual loss",failed,first,low,flush=True)
    if stop > 2000:
        more, batches, work, final = late(x,2000,stop)
        failed += more
        print("later failures, batches, projected steps, final width",more,batches,work,final)
    assert first is None and low is None
    assert all(i < need(t+1) for i,(t,_) in enumerate(failed,1))
    print("budget holds through",stop,"failures",len(failed),"threshold",need(stop))
