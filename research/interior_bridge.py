"""Optional symbolic feasibility check of one cyclic bridge. Requires z3-solver."""
import z3 as z


def bridge(width=6, blocks=9, timeout=45000):
    """A common bridge width for every pair, ending in a matching growth code."""
    if width < 1 or blocks % 9:
        raise ValueError("positive width and a multiple of nine blocks required")
    s = z.SolverFor("QF_BV")
    s.set(timeout=timeout)

    def var(name, limit):
        v = z.BitVec(name, 6)
        s.add(z.ULE(v, limit))
        return v

    def emit(seq, carry, name):
        for j, x in enumerate(seq):
            new = var(f"{name}.{j}", 1)
            s.add(z.ULE(x + carry - 10*new, 9))
            yield new
            carry = new

    steps = 4 * blocks
    ts = [var(f"t{i}", 1) for i in range(blocks)]
    row = [[var(f"x{i}.{j}", 18) for j in range(width)] for i in range(steps)]
    complement = var("comp", 1)
    # Code of last bridge column at each time. Allow either orientation
    # of the 3-periodic background and any starting phase.
    motif = [var(f"motif{j}", 9) for j in range(3)]
    s.add(*[z.Or(x == 1, x == 4) for x in motif], sum(motif) == 6)
    for i, x in enumerate(row):
        t = ts[i//4]
        phase = i % 4
        left = (t, 4+2*t, 2+4*t, 3)[phase]
        gin = (0, 1, 1, t)[phase]
        sin = int(phase == 3)
        expected = (0, 1, t, ts[(i//4+1) % blocks])[phase]
        f = list(emit(x, gin, f"F{i}"))
        code = z.If(complement == 1, 9-motif[i%3], motif[i%3])
        # The final letter is a reset since its code is 1,4,5 or 8.
        b = list(emit(x[::-1], 0, f"B{i}"))[::-1]
        u = [a + l - 10*r for a, l, r in zip(x, f, b)]
        v = [a + r - 10*l for a, l, r in zip(x, f, b)]
        s.add(u[-1] == code, v[-1] == code)
        q = [a+w for a, w in zip([left]+u[:-1], v)]
        g = list(emit(q, sin, f"G{i}"))
        h = list(emit(q[::-1], complement, f"H{i}"))[::-1]
        s.add(h[0] == expected, g[-1] == complement)
        for j, out in enumerate(row[(i+1) % steps]):
            lo = g[j-1] if j else sin
            hi = h[j+1] if j+1 < width else complement
            s.add(out == 2*q[j] + lo + hi - 10*(g[j]+h[j]))
    verdict = s.check()
    if verdict == z.sat:
        m = s.model()
        return str(verdict), [[m.eval(x).as_long() for x in xs]
                               for xs in [[complement], motif, ts]+row]
    return str(verdict), s.reason_unknown() if verdict == z.unknown else None


if __name__ == "__main__":
    print(bridge())
