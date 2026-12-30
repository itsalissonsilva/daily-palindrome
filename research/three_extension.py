"""Necessary local conditions for keeping either side of the driven family.

Time is open. Only the named side of the word must reproduce its prescribed
values. Every added column may finish the experiment in a different state.
Requires z3-solver.
"""
import z3 as z

from .self_similar_interior import tiled
from .three_driven import WORDS


def extension(side, timeout=125000):
    if side not in ("left", "right"):
        raise ValueError("choose left (outer) or right (tile)")
    solver = z.SolverFor("QF_BV")
    solver.set(timeout=timeout)

    def var(key, maximum=18):
        x = z.BitVec(key, 6)
        solver.add(z.ULE(x, maximum))
        return x

    def emit(sums, key, carry=0):
        digits = []
        for j, x in enumerate(sums):
            outgoing = var(f"{key}_{j}", 1)
            digit = x + carry - 10*outgoing
            solver.add(z.ULE(digit, 9))
            digits.append(digit)
            carry = outgoing
        return digits

    left = side == "left"

    def row(i):
        free = [var(f"x{i}_{j}") for j in range(9)]
        word = WORDS[i % 36]
        return word[:6]+free if left else free+word[7:]+tiled(6, i+2)

    rows = [row(i) for i in range(37)]
    for i, sums in enumerate(rows[:-1]):
        a = emit(sums, f"a{i}", 0 if left else var(f"ain{i}", 1))
        b = emit(sums[::-1], f"b{i}", var(f"bin{i}", 1) if left else 0)[::-1]
        pending = 1 if left else var(f"pen{i}", 9)
        q = [x+y for x, y in zip(a, [pending]+b[:-1])]
        g = emit(q, f"g{i}", 0 if left else var(f"gin{i}", 1))
        h = emit(q[::-1], f"h{i}", var(f"hin{i}", 1) if left else 0)[::-1]
        for j, goal in enumerate(rows[i+1]):
            if left or j < len(sums)-3:
                solver.add(g[j]+h[j] == goal)
    status = solver.check()
    return str(status), solver.reason_unknown() if status == z.unknown else None


if __name__ == "__main__":
    for end in ("left", "right"):
        print(end, extension(end), flush=True)
