"""Focused checks for AGENT_GAP_REVIEW.md. No candidate enumeration."""
from itertools import takewhile
import json
from pathlib import Path
import sys

from .carry_absorption import paired_pulse
from .exceptional_dynamics import scan
from .mixed_seam import C0, cap, center, digits, frame
from .seam_linear import cyclic_bits
from .self_similar_interior import complement, ring_pair, wrap

RUN = Path(__file__).parent / "agent_results/mixed-seam-prefix/2026-12-16_1710_agent"


def evidence(name):
    return json.loads((RUN / "evidence" / (name+".json")).read_text(encoding="utf-8"))


def decimal_frames(a, c, frames):
    n = int(digits(wrap(a, [9]+c+[9])))
    rows = []
    for _ in range(4*frames+1):
        s = str(n)
        rows.append([int(x)+int(y) for x, y in zip(s, s[::-1])])
        n += int(s[::-1])
    return rows


def representatives():
    a = evidence("mitm_primary_n17_L11R10")["best_max_prefix"]
    for t in range(12):
        a = cap(a, t)
    try:
        cap(a, 12)
    except ValueError as err:
        assert str(err) == "central sum"
    else:
        raise AssertionError("primary unexpectedly continued")

    data = evidence("mitm_alt_mixed_waves")["alt_waves"]
    rec = next(x for x in data["w7_A"]["mitm"] if (x["n"], x["t0"]) == (15, 1))
    a = rec["best_prefix"]
    c = frame(data["w7_A"]["spec"]["C0"])[-1]
    assert c == complement(data["w7_B"]["spec"]["C0"])
    p = decimal_frames(a, c, 16)
    s = sum(p[0])
    assert sum(a) == 110 and s == 296
    assert (pow(16, 16, 9)-1)*s % 9 != 0
    assert (pow(16, 48, 9)-1)*s % 9 == 0
    for t in range(15):
        i = len(a)+t
        assert p[4*t][i:i+9] == [9]+c+[9]
        c = frame(c)[-1]
    assert p[60][30:39] != [9]+c+[9]
    assert sum(x != y for x, y in zip(a, p[64])) == 14
    print("w5 fails inside frame 12. w7 breaks by frame 15 and misses 14/15 original sums at frame 16.")


def birth_checks():
    for c0 in (C0, [6,13,6,8,6,13,6], [5,10,12,14,12,10,5],
               [3,3], [15,15], [1,1], [0], [0,14,0]):
        c = c0
        alternatives = []
        while True:
            _, b, z, c = frame(c)
            r = b[0]-9*int(b[0] > 9)
            alt = (4 if z[0] > 9 else 14)-r
            ok = (-1 if b[0] > 9 else 0) <= alt <= (9 if b[0] > 9 else 10)
            if ok:
                assert c0 == [0,14,0]
            alternatives.append(alt)
            if c == c0:
                break
        print(c0, alternatives)
    a, c = [17,8,18,1,15], [5,8,5]
    p = decimal_frames(a, c, 2)
    assert digits(p[0]) == "949185342470948"
    assert p[3][6] == 4 and p[4][5:9] == [16,9,1,14]
    assert p[7][7] == 7 and p[8][7] == 15


def side(p, bit):
    out = []
    for v in p:
        bit, digit = divmod(v+bit, 10)
        out.append(digit)
    return out, bit


def forced_prefix(p):
    """The unknown middle supplies just one bit to the high-end scan."""
    lo, _ = side(p, 0)
    outcomes = []
    for bit in (0, 1):
        hi, g = side(p[::-1], bit)
        high = [g]*g + hi[::-1]
        assert any(x != y for x, y in zip(lo, high))
        outcomes.append((g, [x+y for x, y in zip(lo, high)]))
    (g, a), (other, b) = outcomes
    assert g == other
    return g, [x for x, y in takewhile(lambda pair: pair[0] == pair[1], zip(a, b))]


def merger_check():
    p = paired_pulse()[8][:-16]
    assert len(p) == 47
    assert p[16:] == (center(7)+complement(center(7)[1:-1]))*2+center(7)
    # Overlap of the two ends is harmless. We allow both incoming bits.
    for t in range(9, 56):
        if t == 55:
            assert len(p) == 21 and p[:3] == [6,18,11]
        growth, p = forced_prefix(p)
        assert growth == (t % 2 if t < 55 else 0)
    print("Paired family, all k >= 1. First alternation failure at addition 55.")


def pin_check():
    """Pin 1, eight free columns. No pre-locks in the exclusion query."""
    sys.path.insert(0, str(RUN / "experiments"))
    from inspect_w5_defect import build_w5_strip, z
    solver, rows, history, cm, j = build_w5_strip(8, 1, 60000)

    def forward(row, bit):
        for x in row:
            bit = z.UGE(x+z.If(bit, z.BitVecVal(1, 5), z.BitVecVal(0, 5)),
                        z.BitVecVal(10, 5))
        return bit

    for t, row in enumerate(rows):
        w = history[t]
        q = ring_pair(w)[0]
        solver.add(forward(row, z.Bool(f"fin_{t}")) == bool(scan(w, cyclic_bits(w))[1]))
        qvars = [z.BitVec(f"q_{t}_{i}", 5) for i in range(9)]
        solver.add(forward(qvars, z.Bool(f"Fin_{t}")) == bool(scan(q, cyclic_bits(q))[1]))
    solver.push()
    for t, row in enumerate(rows):
        solver.add(*[v == history[t][cm[i]] for i, v in enumerate(row)])
    control = solver.check()
    solver.pop()
    print("Control", control)
    assert control == z.sat
    solver.push()
    solver.add(z.Or(*[row[j] != history[t][0] for t, row in enumerate(rows)
                      if t not in (13, 37)],
                    z.And(rows[13][j] != 6, rows[13][j] != 15),
                    z.And(rows[37][j] != 12, rows[37][j] != 3)))
    status = solver.check()
    solver.pop()
    print("Other deviations", status)
    assert status == z.unsat
    for t, row in enumerate(rows):
        if t not in (13, 37):
            solver.add(row[j] == history[t][0])
    solver.add(rows[13][j] == 15, rows[37][j] == 12)
    status = solver.check()
    print("Single pulse", status)
    assert status == z.sat


if __name__ == "__main__":
    representatives()
    birth_checks()
    merger_check()
    if "--pin" in sys.argv:
        pin_check()
