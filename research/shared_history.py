"""Shared growth schedules, exact center checks and sharp separated witnesses."""
from functools import lru_cache
from itertools import product

from research.flat_depth import G, S, edges, possible_growth, realize, row, step, timing

FRONT = (1, 1, 0, 9)
INNER = (0, 3, 3, 9, 9, 0, 0)
CYCLE = (2, 4, 8, 16, 14, 10)


def parents(word, mode, outside):
    """All local preimages. No center condition or final carry matching."""
    if mode not in ("S", "G"):
        raise ValueError(mode)
    if outside:
        frames = (G if mode == "G" else S,)
    else:
        frames = product(range(2), range(2), range(10) if mode == "G" else (10,))
    paths = {(s, ()) for s in frames}
    for q in word:
        paths = {(t, v+(u,)) for s, v in paths for u, t in edges(s, q)
                 if v or u or not outside}
    return {v for _, v in paths}


@lru_cache(maxsize=16384)
def allows(word, modes, outside):
    """Read flags newest first. Prefer this on short words and short schedules."""
    return not modes or any(allows(p, modes[1:], outside)
                            for p in parents(word, modes[0], outside))


def joint(word, modes):
    """Every nonempty block that fits at every requested history length."""
    for r in range(1, len(modes)+1):
        stop = len(word)-modes[:r].count("G")
        for i in range(stop):
            for j in range(i+1, stop+1):
                if not allows(word[i:j], modes[:r], i == 0):
                    return False
    return True


def exact_parents(word, mode):
    """Mirror each proposed half and replay the actual addition, including center."""
    length = len(word) - int(mode == "G")
    if length < 1:
        return set()
    result = set()
    for v in parents(word[:(length+1)//2], mode, True):
        if length % 2 and v[-1] % 2:
            continue
        p = v + v[:length//2][::-1]
        if row(step(realize(p))) == word:
            result.add(p)
    return result


def counts(word, modes):
    levels = {word}
    sizes = []
    for mode in modes:
        levels = {p for w in levels for p in exact_parents(w, mode)}
        sizes.append(len(levels))
    return sizes


def first_path(n, d):
    modes = ""
    for _ in range(d):
        if max(row(n)) < 10:
            raise ArithmeticError("earlier carry-free row")
        y = step(n)
        modes = ("G" if len(str(y)) > len(str(n)) else "S") + modes
        n = y
    if max(row(n)) >= 10:
        raise ArithmeticError("endpoint is not carry-free")
    return row(n), modes


def sharp(j):
    """First failure after two additions. j is the number of extra zero columns."""
    if j < 0:
        raise ValueError(j)
    p = (5, 0, 0, 9) + (0,)*(2+j) + (1, 10, 4, 0, 0, 0)
    v = 2*len(p)
    # Two digit redistributions preserve the row and impose the phase modulo 99.
    n = realize(p+p[::-1]) - 2*(10**(v-1)-1) + (4-j%2)*(10**(v-4)-1000)
    u = (10, 0, 0, 18) + (0,)*(2+j) + (3, 0, 9, 0, 0, 0)
    q = FRONT + (9,) + (0,)*j + INNER
    if row(n) != p+p[::-1] or row(step(n)) != u+u[::-1]:
        raise ArithmeticError("intermediate rows", j)
    if first_path(n, 2) != (q+(0,)+q[::-1], "GS"):
        raise ArithmeticError("endpoint", j)
    a = 3*v+3
    for k, x in enumerate((n, step(n), step(step(n)))):
        if x % 11 or x % 9 != 196*pow(2, a+k, 9) % 9:
            raise ArithmeticError("residue", j, k)
        w = len(str(x))
        if v >= 1416 and not 2*w+348 <= a+k <= 4*w-1412:
            raise ArithmeticError("age", j, k)
    return n


def check():
    for seed, block, i, history in [(26655944562, FRONT, 0, "GGGSS"),
                                    (2622850937290582261, INNER, 3, "GSGSS")]:
        q, modes = first_path(seed, 5)
        if q[i:i+len(block)] != block or modes != history:
            raise ArithmeticError("placement", seed)
    prior = parents(INNER, "G", False)
    if len(prior) != 13 or any(map(possible_growth, prior)):
        raise ArithmeticError("polynomial check")
    for j in (0, 1, 2, 17, 696, 697):
        sharp(j)
    for p, q in zip(CYCLE, CYCLE[1:]+CYCLE[:1]):
        a = int(p >= 10)
        for h in (10, q//2):
            s = (a, a, h)
            if (p, s) not in edges(s, q):
                raise ArithmeticError("loop", s, p, q)
    return {
        "last growth masks": [timing(w) for w in (FRONT, INNER)],
        "exterior schedules": ["".join(s) for s in product("GS", repeat=3)
                               if allows(FRONT, "".join(s), True)],
        "interior schedules": ["".join(s) for s in product("GS", repeat=2)
                               if allows(INNER, "".join(s), False)],
        "first seed": sharp(0),
        "joint": [joint(row(n), "GGSSS") for n in (11111110, 102111020)],
        "exact levels": [counts(row(n), "GGSSS") for n in (11111110, 102111020)],
    }


if __name__ == "__main__":
    for label, result in check().items():
        print(label, result)
