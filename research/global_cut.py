"""Spatial reachability of periodic decimal strips, with a free or physical left cut."""
import argparse
import json
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic

from .exceptional_dynamics import scan
from .seam_linear import TILE, cyclic_bits
from .self_similar_interior import ring_pair

ROOT = Path(__file__).resolve().parents[1]
SOLVER = ROOT / ".tmp" / "lyc48solver"
P = 48


def wave_table():
    cells = []
    row = TILE
    for _ in range(P):
        q, nxt = ring_pair(row)
        f, b, F, H = [scan(w, cyclic_bits(w)) if d == 1 else
                      scan(w[::-1], cyclic_bits(w[::-1]))[::-1]
                      for w in (row, q) for d in (1, -1)]
        cells.append(list(zip(row, q, f, b, F, H)))
        row = nxt
    assert row == TILE
    return cells


WAVE = wave_table()


class CNF:
    def __init__(self):
        self.n = 0
        self.buf = []

    def var(self):
        self.n += 1
        return self.n

    def add(self, *lits):
        self.buf.append(" ".join(map(str, lits)) + " 0\n")

    def choice(self, n):
        a = [self.var() for _ in range(n)]
        self.add(*a)
        # Sequential at-most-one.
        prev = None
        for x in a:
            y = self.var()
            self.add(-x, y)
            if prev:
                self.add(-prev, -x)
                self.add(-prev, y)
            prev = y
        return a

    def solve(self, timeout):
        with TemporaryDirectory(dir=ROOT / ".tmp") as tmp:
            path = Path(tmp) / "strip.cnf"
            path.write_text(f"p cnf {self.n} {len(self.buf)}\n" + "".join(self.buf),
                            encoding="ascii", newline="\n")
            exe = SOLVER / "bin" / "z3.exe"
            cmd = [str(exe) if exe.exists() else "z3", "-dimacs", f"-T:{timeout}", str(path)]
            res = subprocess.run(cmd, capture_output=True, text=True)
            out = res.stdout
            if "s UNSATISFIABLE" in out:
                return "unsat", None
            if "s SATISFIABLE" in out:
                return "sat", {int(x) for line in out.splitlines() if line.startswith("v ")
                               for x in line.split()[1:] if int(x) > 0}
            if "timeout" in out or "UNKNOWN" in out:
                return "unknown", None
            raise RuntimeError((out[:300], res.stderr[:300]))


def bit(x, v):
    return x if v else -x


class Cell:
    def __init__(self, c):
        self.p = c.choice(19)
        self.u = c.choice(12)  # Index 11 encodes -1. tau swaps 10 and -1.
        self.q = c.choice(19)
        self.f, self.b, self.F, self.H = (c.var() for _ in range(4))

    def read(self, vals):
        def val(a):
            return next(i for i, x in enumerate(a) if x in vals)
        return (val(self.p), val(self.q), *(int(x in vals) for x in
                                          (self.f, self.b, self.F, self.H)))

    def encode(self, c, left, right, nxt):
        # Regular growth codes. The mixed case p=9 copies both input bits.
        for k, x in enumerate(self.p):
            if k != 9:
                c.add(-x, bit(self.f, k > 9))
                c.add(-x, bit(self.b, k > 9))
                c.add(-x, self.u[k if k < 9 else k-9])
        for f in (0, 1):
            for b in (0, 1):
                c.add(-self.p[9], -bit(left.f, f), -bit(right.b, b),
                      self.u[9+f-10*b])
        for src, dst in ((left.f, self.f), (right.b, self.b)):
            for a in (0, 1):
                c.add(-self.p[9], -bit(src, a), bit(dst, a))
        for i, x in enumerate(self.u):
            c.add(-x, *(self.p[k] for k in range(19)
                        if k == 9 and i in (0, 9, 10, 11) or
                        k != 9 and k - 9*int(k > 9) == i))
        # Supports for the ternary sum q = u_left + tau(u).
        for i, x in enumerate(left.u):
            a = i if i < 11 else -1
            for j, y in enumerate(self.u):
                v = j if j < 10 else (-1 if j == 10 else 10)
                k = a + v
                if 0 <= k <= 18:
                    c.add(-x, -y, self.q[k])
                    c.add(-x, -self.q[k], y)
                    c.add(-y, -self.q[k], x)
                else:
                    c.add(-x, -y)
            c.add(-x, *self.q[max(0, a-1):a+11])
        for j, y in enumerate(self.u):
            v = j if j < 10 else (-1 if j == 10 else 10)
            c.add(-y, *self.q[max(0, v-1):v+11])
        # Stay table in both directions.
        supports = [[] for _ in range(19)]
        for k, q in enumerate(self.q):
            for l in (0, 1):
                for r in (0, 1):
                    F, H = (k+l)//10, (k+r)//10
                    y = (k+l) % 10 + (k+r) % 10
                    z = c.var()
                    inputs = (q, bit(left.F, l), bit(right.H, r))
                    for lit in (*inputs, bit(self.F, F), bit(self.H, H), nxt.p[y]):
                        c.add(-z, lit)
                    c.add(*(-lit for lit in inputs), z)
                    supports[y].append(z)
        for y, choices in enumerate(supports):
            c.add(-nxt.p[y], *choices)


def build(n, pin, mode):
    # column 0 is the neighbor of the pinned column 1
    c = CNF()
    rows = [{j: Cell(c) for j in range(-n, 3)} for _ in range(P)]
    diffs = []
    for t, row in enumerate(rows):
        # The unmodelled incoming growth digit d = u + b - f is decimal.
        for i, lit in enumerate(row[-n].u):
            for b in (0, 1):
                for f in (0, 1):
                    if not 0 <= (i if i != 11 else -1)+b-f <= 9:
                        c.add(-lit, -bit(row[1-n].b, b), -bit(row[-n].f, f))
        for j in range(1-n, 2):
            row[j].encode(c, row[j-1], row[j+1], rows[(t+1) % P][j])
        w = WAVE[t]
        a = row[1]
        for lit in (a.p[w[pin][0]], bit(a.f, w[pin][2]), bit(a.F, w[pin][4]),
                    bit(row[2].b, w[pin+1][3]), bit(row[2].H, w[pin+1][5])):
            c.add(lit)
        ref = w[pin-1][0]
        diffs.append(-row[0].p[ref])
        if mode.startswith("period"):
            period = int(mode[6:])
            assert P % period == 0
            before = rows[t % period]
            if t >= period:
                x, y = row[-n], before[-n]
                for a, b in zip([*x.u, x.f, x.F, row[1-n].H],
                                [*y.u, y.f, y.F, before[1-n].H]):
                    c.add(a, -b)
                    c.add(-a, b)
        if mode in ("physical", "depart"):
            l = row[-n]
            c.add(l.u[0])
            c.add(-l.f)
            c.add(-l.F)
            c.add(row[1-n].p[17])
        if mode == "control":
            for j in range(1-n, 1):
                c.add(row[j].p[w[(j+pin-1) % 12][0]])
        if mode in ("single", "double"):
            assert pin == 1
            c.add(row[0].p[{13: 15, 37: 3 if mode == "double" else ref}.get(t, ref)])
    if mode in ("any", "depart"):
        c.add(*diffs)
    return c, rows


def run(n, pin, mode, timeout):
    start = monotonic()
    c, rows = build(n, pin, mode)
    status, vals = c.solve(timeout)
    rec = dict(n=n, pin=pin, mode=mode, result=status, seconds=round(monotonic()-start, 2))
    if vals:
        cells = [[row[j].read(vals) for j in range(1-n, 2)] for row in rows]
        rec["diff"] = [[t for t, row in enumerate(cells)
                        if row[-1-d][0] != WAVE[t][(pin-d) % 12][0]]
                       for d in range(n+1)]
        rec["cells"] = cells
    return rec


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("jobs", nargs="+", help="mode:pin:free")
    ap.add_argument("--timeout", type=int, default=45)
    ap.add_argument("--log", type=Path)
    args = ap.parse_args()
    for job in args.jobs:
        mode, pin, n = job.split(":")
        rec = run(int(n), int(pin), mode, args.timeout)
        print(job, rec["result"], rec["seconds"], rec.get("diff", [[], []])[1], flush=True)
        if args.log:
            with args.log.open("a", encoding="utf8") as fp:
                print(json.dumps(rec), file=fp)
