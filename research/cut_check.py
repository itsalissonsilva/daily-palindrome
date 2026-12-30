"""Check periodic left interfaces independently with bit-vector decimal addition."""
import argparse
import json
from time import monotonic

from .cut_pdr import z, WAVE, cut
from .global_cut import P


def interface(n, pin, period, timeout):
    if P % period:
        raise ValueError(period)
    solver = z.SolverFor("QF_BV")
    solver.set(timeout=timeout*1000)

    def bounded(name, m):
        x = z.BitVec(name, 5)
        solver.add(z.ULE(x, m))
        return x

    def bit(k):
        return z.BitVecVal(k, 5)

    def emit(p, c):
        return z.If(z.UGE(p+c, 10), p+c-10, p+c), z.If(z.UGE(p+c, 10), bit(1), bit(0))

    rows = [[bounded(f"p{i}_{j}", 18) for j in range(n)] + [bit(w[pin][0])]
            for i, w in enumerate(WAVE)]
    # U+1 has range 0..11. The leftmost digit equals U + b - f.
    lft = [(bounded(f"u{k}", 11), bounded(f"f{k}", 1), bounded(f"F{k}", 1),
            bounded(f"H{k}", 1)) for k in range(period)]
    for t, row in enumerate(rows):
        u1, f, F, H0 = lft[t % period]
        _, ef, b, eF, H = map(bit, cut(WAVE[t], pin))
        hi = []
        for x in row[::-1]:
            d, b = emit(x, b)
            hi.append(d)
        d = u1+b-f-1
        solver.add(z.ULE(d, 9))
        joins = []
        for x, h in zip(row, reversed(hi)):
            lo, f = emit(x, f)
            joins.append(d+lo)
            d = h
        solver.add(f == ef)
        high = []
        for q in joins[::-1]:
            digit, H = emit(q, H)
            high.append(digit)
        solver.add(H == H0)
        for q, h, y in zip(joins, reversed(high), rows[(t+1) % P]):
            digit, F = emit(q, F)
            solver.add(digit+h == y)
        solver.add(F == eF)
    result = solver.check()
    return str(result)


def check_trace(rec):
    n, pin, rows = rec["n"], rec["pin"], rec["cells"]
    assert n >= 1 and len(rows) == P
    for t, row in enumerate(rows):
        right = WAVE[t][pin+1]
        assert len(row) == n+1
        assert all(row[n][k] == WAVE[t][pin][k] for k in (0, 2, 4))
        for j, (p, q, f, b, F, H) in enumerate(row):
            assert 0 <= p <= 18 and 0 <= q <= 18
            r, R = (row[j+1] if j < n else right)[3::2]
            assert (p+r)//10 == b and (q+R)//10 == H
            nxt = rows[(t+1) % P][j][0]
            if j:
                x, _, a, _, A, _ = row[j-1]
                assert q == (p+a) % 10 + (x+b) % 10 and (p+a)//10 == f
                assert (q+A)//10 == F and (q+A) % 10 + (q+R) % 10 == nxt
            else:
                assert any((p+a)//10 == f and 0 <= q-(p+a) % 10 <= 9 for a in (0, 1))
                assert any((q+A)//10 == F and (q+A) % 10 + (q+R) % 10 == nxt
                           for A in (0, 1))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--traces", nargs="*", default=[])
    parser.add_argument("--width", type=int, default=8)
    parser.add_argument("--period", type=int, default=4)
    parser.add_argument("--timeout", type=int, default=45)
    args = parser.parse_args()
    for fn in args.traces:
        with open(fn) as f:
            for rec in map(json.loads, f):
                if rec["result"] == "sat":
                    check_trace(rec)
                    print("replayed", rec["mode"], rec["pin"], rec["n"], flush=True)
    if args.width:
        for pin in (0, 1):
            t = monotonic()
            print(args.width, pin, args.period, interface(args.width, pin, args.period, args.timeout),
                  round(monotonic()-t, 2), flush=True)
