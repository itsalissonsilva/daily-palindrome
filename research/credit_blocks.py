"""Checkpoint certificates for the partial exterior. Run from repository root.

python -B -m research.credit_blocks --stop 100000 --output research/credit_blocks.json
"""
import argparse
import json
from pathlib import Path
from research.prefix_replay import forward
from research.credit_reverse import cost
from research.energy_tail import step, pairs


def horizon(t, length):
    return max(1, length//(32 if t < 2000 else 8))


def common(w):
    a = forward(w, 0)[0]
    b = forward(w, 1)[0]
    k = next((i for i, (u, v) in enumerate(zip(a, b)) if u != v), len(a))
    return a[:k]


def small_blocks(stop):
    """Scalar implementation for the daily tests. No NumPy dependency."""
    n = 196
    open_at = 260
    data = []
    for t in range(stop):
        if t == open_at:
            length = len(str(n))
            w = pairs(n)[:9*length//20]
            base = t
            open_at = min(stop, t+horizon(t, length))
            smallest = None
        n = step(n)
        if t >= 260:
            w = common(w)
            delay = t+1-base
            surplus = sum(map(cost, w))-10*(length+delay)
            if not w or surplus <= 0 or pairs(n)[:len(w)] != w:
                raise ValueError(("unproved offset", base, delay, surplus))
            smallest = min(surplus, smallest) if smallest is not None else surplus
            if t+1 == open_at:
                data.append([base, length, delay, len(w), smallest])
    return data


def replay(stop):
    """Advance the actual orbit separately. Only outer sums enter each certificate."""
    import numpy as np
    index = np.arange(stop+4, dtype=np.int32)

    def scan(p, start):
        last = np.maximum.accumulate(np.where(p == 9, 0, index[1:len(p)+1]))
        c = np.empty(len(p)+1, dtype=np.int16)
        c[0] = start
        c[1:] = p >= 10
        c[1:] = c[last]
        return p+c[:-1]-10*c[1:], int(c[-1])

    def project(p):
        lo = scan(p, 0)[0]
        out = []
        for u in (0,1):
            h, grow = scan(p[::-1], u)
            if grow:
                out.append(lo + np.concatenate((np.array([1],dtype=np.int16), h[:0:-1])))
            else:
                out.append(lo + h[::-1])
        diff = np.flatnonzero(out[0] != out[1])
        return out[0][:diff[0]] if diff.size else out[0]

    n = np.array([6,9,1], dtype=np.int16)
    opened = 260
    data = []
    for t in range(stop):
        p = n+n[::-1]
        if t == opened:
            length = len(n)
            base = t
            w = p[:9*length//20].copy()
            opened = min(stop, t+horizon(t, length))
            smallest = None
        n, growth = scan(p, 0)
        if growth:
            n = np.append(n, np.int16(1))
        if t < 260:
            continue
        w = project(w)
        delay = t+1-base
        surplus = int(((w-4)*(w-5)).sum())-10*(length+delay)
        assert len(w) and surplus > 0, (t, delay, surplus)
        smallest = min(surplus, smallest) if smallest is not None else surplus
        assert np.array_equal(w, n[:len(w)] + n[::-1][:len(w)])
        if t+1 == opened:
            data.append([base, length, delay, len(w), smallest])
    return data


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--stop", type=int, default=2000)
    parser.add_argument("--output", type=Path)
    a = parser.parse_args()
    if a.stop < 261:
        parser.error("stop must be at least 261")
    rows = replay(a.stop)
    prefix = min(a.stop,850)
    assert replay(prefix) == small_blocks(prefix)
    assert sum(r[2] for r in rows) == a.stop-260
    print("blocks",len(rows),"last",rows[-1],"smallest margin",min(rows,key=lambda r:r[4]))
    if a.output:
        a.output.write_text(json.dumps({"fields":["anchor","input_width","steps","last_prefix","min_half_margin"],
            "stop":a.stop,"rows":rows}, indent=1)+"\n", encoding="utf-8")
