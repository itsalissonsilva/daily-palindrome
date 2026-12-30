"""Exact externally driven 36-pair family. Only position 6 and its reflection are controlled."""
from .alternating_center import column_step
from .self_similar_interior import tiled, wrap

DIGITS = "0123456789ABCDEFGHI"
WORDS = [list(map(DIGITS.index, line)) for line in """HDE59F5A4A
H502BC1DAA
H6B48A4AA4
H8HD493A4A
HDE5I729AA
H502AE6514
H6B46DD3DA
H8HD11IEEA
HDE5B59A1D
H501FF514A
H6B2F5BDAA
H8H8H2ICA4
HDEEE2A59A
H5021F3DA1
H6B46EEEA4
H8HD14A1DA
HDE5BA24AA
H501F6ICA4
H6B2F5159A
H8H8H21DA1
HDEEE19AA4
H5021EA14A
H6B46C34AA
H8HD095EA4
HDE5A931DA
H501D169AA
H6B2AAIC14
H8H865159A
HDEEA33DA1
H501D85EA4
H6B2B511DA
H8H88E24AA
HDEEE7ICA4
H50226A59A
H6B48GADA1
H8HD5BDAA4""".splitlines()]


def physical(t, copies=4):
    # The symmetry center advances half a position per pair.
    return wrap(WORDS[t % 36], tiled(3*copies+t, t+2))


def real_pair(p):
    q = column_step(p)
    assert p[0] == 17 and len(q) == len(p)+1 and q[0] == 8
    return column_step(q)


def errors(t, copies=4):
    out = real_pair(physical(t, copies))
    goal = physical(t+1, copies)
    assert len(out) == len(goal)
    return {j: (x, y) for j, (x, y) in enumerate(zip(out, goal))
            if x != y and 2*j < len(goal)}


def check(copies=4, pairs=72):
    for t in range(pairs):
        mismatches = errors(t, copies)
        assert mismatches.keys() <= {6}, (t, mismatches)
    assert physical(36, copies) == physical(0, copies+12)


if __name__ == "__main__":
    check()
    print("First pair, actual and required sums", errors(0))
    print("Mismatches per 36 pairs", sum(len(errors(i)) for i in range(36)))
