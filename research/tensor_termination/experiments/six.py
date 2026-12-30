"""Holdout from Hughes, https://hexagonmath.org/pdf/2612.02859v1, pp. 1-2."""
from certificates.blocks import contract, require, verify
from experiments.prefix import digits, value


CENTER = tuple(map(int, "5120533331114012031402333345503345444504511114303"
                        "0303402105410435042415533433154131110322133335011"))


def seed(family, m):
    if family == "x":
        return ((1, 3, 3, 5, 3, 5) + (5,)*m + CENTER +
                (0,)*m + (0, 0, 3, 4, 4, 3))
    return ((1, 3, 3, 4, 3) + (0,)*m + tuple(5-d for d in CENTER) +
            (5,)*m + (5, 2, 4, 4, 3))


def trajectory(word, steps):
    for _ in range(steps):
        require(word != word[::-1], "hit during sampling")
        yield word
        n = value(word[::-1], 6) + value(word, 6)
        word = digits(n, 6)[::-1]


def infer(u, v):
    """Hypothesize two symmetric insertion positions using two samples."""
    for i in range(1, len(u)//2 + 1):
        a, b = v[i:i+3], v[-i-3:-i]
        if u[:i] + a + u[i:-i] + b + u[-i:] == v:
            return [(u[:i], False), (a, True), (u[i:-i], False),
                    (b, True), (u[-i:], False)]
    raise ValueError("no symmetric insertions")


def check():
    require(len(CENTER) == 98, "center length")
    result = []
    for family in ("x", "y"):
        for r in range(3):
            rows = list(trajectory(seed(family, r), 48))
            for i in range(1, 4):
                require(rows[12*i] == seed(family, r+3*i), "incorrect family")
            phases = [infer(rows[i], rows[i+12]) for i in range(24, 36)]
            values = verify(6, phases, start=value(rows[24][::-1], 6))
            # Establish the exact family parameter for every future lap.
            j = 6 if family == "x" else 5
            a, b = ((5,)*3, (0,)*3) if family == "x" else ((0,)*3, (5,)*3)
            root = rows[24]
            form = [(root[:j], False), (a, True), (root[j:-j], False),
                    (b, True), (root[-j:], False)]
            require(values[0] == contract(6, form), "parameter identity")
            result.append(dict(family=family, residue=r, start_width=len(rows[0]),
                               entry_step=24, period=12, degree=len(values[0])-1,
                               insertion_offsets=[len(row[0][0]) for row in phases]))
    return result
