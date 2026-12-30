"""Exact Horn reachability for fixed period, with no width bound."""
import argparse
import sys
from time import monotonic

from .global_cut import P, SOLVER, WAVE

sys.path.insert(0, str(SOLVER))
import z3 as z


def cut(w, j):
    p, _, f, _, F, _ = w[j]
    _, _, _, b, _, H = w[(j+1) % len(w)]
    return ((p+b) % 10, f, b, F, H)


def system(period, goal, reverse=False, timeout=60):
    fp = z.Fixedpoint()
    fp.set(engine="spacer", timeout=1000*timeout)
    sort = z.BitVecSort(8*period)
    reach = z.Function("Reach", sort, z.BoolSort())
    bad = z.Function("Found", z.BoolSort())
    fp.register_relation(reach, bad)
    x, y = z.Consts("x y", sort)
    fp.declare_var(x, y)

    def fields(v, t):
        k = 8*t
        return tuple(z.ZeroExt(5-w, z.Extract(k+i+w-1, k+i, v))
                     for i, w in [(0, 4), (4, 1), (5, 1), (6, 1), (7, 1)])

    def digit(v):
        return z.If(z.UGE(v, 10), v-10, v)

    def carry(v):
        return z.If(z.UGE(v, 10), z.BitVecVal(1, 5), z.BitVecVal(0, 5))

    def total(t):
        d, f, b, F, H = fields(x, t)
        D, g, r, G, R = fields(y, t)
        return D+10*b-r

    source, target, edges = [], [], []
    for t in range(period):
        d, f, b, F, H = fields(x, t)
        D, g, r, G, R = fields(y, t)
        source.extend((d == 7+b, f == 1, F == 0, H == 1))
        target.extend(a == v for a, v in zip(fields(x, t), goal[t]))
        p = total(t)
        q = d+digit(p+f)
        edges.extend((z.ULE(d, 9), z.ULE(D, 9), z.ULE(p, 18),
                      g == carry(p+f), G == carry(q+F), H == carry(q+R),
                      total((t+1) % period) == digit(q+F)+digit(q+R)))
    src, dst = z.And(source), z.And(target)
    if reverse:
        src, dst = dst, src
    fp.rule(reach(x), src)
    fp.rule(reach(x if reverse else y), z.And(reach(y if reverse else x), *edges))
    fp.rule(bad(), z.And(reach(x), dst))
    return fp, bad


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--timeout", type=int, default=90)
    parser.add_argument("--reverse", action="store_true")
    parser.add_argument("--control", action="store_true")
    args = parser.parse_args()
    goal = [cut(w, 1) for w in WAVE]
    if args.control:
        # Physical column 1 of the known four-cycle, right bits fixed by column 2.
        from .alternating_center import Exterior
        ex = Exterior(0)
        from .exceptional_dynamics import scan
        goal = []
        for t in range(0, 8, 2):
            bits = []
            for i in (t, t+1):
                row = ex.A[i]+ex.B[i]*2
                bits.extend([scan(row, 0)[1], scan(row[::-1], 0)[::-1][2]])
            goal.append(((ex.A[t][1]+bits[1]) % 10, *bits))
    fp, bad = system(len(goal), goal, args.reverse, args.timeout)
    start = monotonic()
    try:
        result = str(fp.query(bad()))
    except z.Z3Exception as e:
        result = "unknown " + str(e)
    print(result, round(monotonic()-start, 3))
    if result in ("sat", "unsat"):
        print(fp.get_answer())
    print(fp.statistics())
