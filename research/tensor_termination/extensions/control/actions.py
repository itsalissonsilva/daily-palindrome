"""Compile finite actions on all higher digits into ordinary controlled rules."""
from itertools import product

from check import verify
from model import Machine, Solution, digits, val


def compile_actions(states, delta, act, mul, rule):
    """Actions are numbered from identity 0. mul[g][h] means g after h.

    act[g][d] is the output digit and the residual action after reading d.
    rule(p, d, z) returns choices (next control, new low-first word, action).
    """
    q, size = len(delta[0]), len(act)
    group = range(size)
    for g, h, d in product(group, group, range(q)):
        assert mul[0][g] == mul[g][0] == g
        assert act[0][d] == (d, 0)
        b, j = act[h][d]
        assert (b == 0) == (d == 0)
        c, k = act[g][b]
        assert act[mul[g][h]][d] == (c, mul[k][j])
    for a, b, c in product(group, repeat=3):
        assert mul[mul[a][b]][c] == mul[a][mul[b][c]]
    # Tagged digit (d,h) is d + q*h. A top tagged zero with h != 0
    # is never emitted. Give malformed words a separate absorbing summary.
    empty = (0,)*size
    bad = None
    summaries = [empty]
    index = {empty: 0}
    rows = []
    for z in summaries:
        row = []
        for letter in range(q*size):
            h, d = divmod(letter, q)
            if z is bad or (z == empty and d == 0 and h):
                y = bad
            else:
                y = tuple(delta[z[mul[j][h]]][b] for b, j in
                          (act[g][d] for g in group))
            if y not in index:
                index[y] = len(summaries)
                summaries.append(y)
            row.append(index[y])
        rows.append(tuple(row))

    rules = {}
    for s, letter, i in product(range(states*size), range(q*size), range(len(rows))):
        p, g = divmod(s, size)
        h, d = divmod(letter, q)
        z = summaries[i]
        if z is bad or (z == empty and d == 0):
            rules[s,letter,i] = ((s, ()),)
            continue
        b, j = act[g][d]
        pending = mul[j][h]
        choices = []
        for r, word, t in rule(p, b, z[pending]):
            u = tuple(word)
            assert 0 <= r < states and all(0 <= e < q for e in u)
            if z == empty:
                while u and u[-1] == 0:
                    u = u[:-1]
            tail = mul[t][pending]
            if u:
                choices.append((r*size, u[:-1]+(u[-1]+q*tail,)))
            else:
                choices.append((r*size+tail, ()))
        rules[s,letter,i] = tuple(choices)
    return Machine(states*size, tuple(rows), rules)


# Four masks for replacing higher 2s by 1s after an even or odd number
# of zeros. Composition is union, since the masks never change zero positions.
ACT = tuple(((0, ((g & 1) << 1) | (g >> 1)), (1, g),
             (1 if g & 1 else 2, g)) for g in range(4))
MUL = tuple(tuple(g | h for h in range(4)) for g in range(4))
# Empty, nonempty without 2, contains a 2.
DELTA = ((0, 1, 2), (1, 1, 2), (2, 2, 2))


def ternary(mode):
    def rule(p, d, z):
        if d == 2:
            if mode == "cycle":
                return ((0, (2,), 1),)
            if mode == "escape":
                return ((0, (2, 1), 1),)
            return ((0, (1, 0), 1),) if z == 2 else ((0, (1,), 2),)
        return ((0, (), 1 if d == 0 else 2),)
    return compile_actions(1, DELTA, ACT, MUL, rule)


def apply_mask(mask, word):
    parity = 0
    for d in word:
        yield 1 if d == 2 and (mask >> parity) & 1 else d
        parity ^= (d == 0)


def decoded(s, x):
    """Evaluate pending actions on the entire word without using mul or act."""
    word = ()
    for letter in reversed(digits(x, 12)):
        h, d = divmod(letter, 3)
        word = (d,)+tuple(apply_mask(h, word))
    return val(tuple(apply_mask(s, word)), 3)


def direct(x):
    m, d = divmod(x, 3)
    tail = digits(m, 3)
    if d == 2:
        extended = 2 in tail
        m = val(tuple(apply_mask(1 if extended else 2, tail)), 3)
        return (9 if extended else 3)*m+1
    return val(tuple(apply_mask(1 if d == 0 else 2, tail)), 3)


def main():
    if not __debug__:
        raise SystemExit("Enable Python assertions.")
    m = ternary("finish")
    sol = Solution(m)
    assert sol.status == "strong"
    verify(sol.certificate(), m.plain())
    steps = 0
    for start in range(3**8):
        x, s, y = start, 0, val(digits(start, 3), 12)
        predicted = sol.times(s, y+1)
        t = 0
        while x:
            assert t < 2*8+8
            ((s, n),) = m.integer_edges(s, y+1)
            y = n-1
            x = direct(x)
            assert decoded(s, y) == x and bool(x) == bool(y)
            t += 1
        assert predicted == t
        steps += t
    for mode in ("cycle", "escape"):
        m = ternary(mode)
        sol = Solution(m)
        assert set(sol.loops()) == {mode}
        verify(sol.certificate(), m.plain())
    print("Verified finite suffix actions on", 3**8, "starts and", steps,
          "transitions, plus a cycle and an escape")


if __name__ == "__main__":
    main()
