"""Exact examples for the local insertion module at time 13.

Run python -B -m research.insertion_module from the project root.
Each map sends a coordinate vector to another coordinate vector or to zero.
Sets of column indices therefore represent the corresponding subspaces.
"""

from .singular_certificate import add, free
from .survival_minor import realize


def check_module(n, target=None):
    assert (n, target) in ((3, None), (4, None), (5, 0), (5, 1))
    v, x, d = 0, 1, 2
    a = (x, d) + (None,)*(n - 2)
    b = (None, None) + tuple(range(3, n)) + (target,)

    def action(word, i):
        for letter in reversed(word):
            if i is None:
                return None
            i = {"A": a, "B": b}[letter][i]
        return i

    def image(word, space):
        return {action(word, i) for i in space} - {None}

    def closure(words, seed):
        space = set(seed)
        while True:
            enlarged = space.union(*(image(w, space) for w in words))
            if enlarged == space:
                return space
            space = enlarged

    # The readout selects x. Compute the entire positive-block span.
    generators = ("A", "BA", "BBA")
    first = set().union(*(image(w, {x}) for w in generators))
    h = closure(generators, first)
    k = h | {x}
    D = image("A", k)
    assert h == set(range(2, n)) and D == {d}
    assert h == D | image("B", D) | image("BB", D)
    assert action("A", v) == x and v != x and x not in h
    assert len(k) - len(D) == n - 2
    full = closure(("A", "B"), {d})
    escaped = not image("B", h) <= h
    assert escaped == (n == 5) == (h != full)
    values = tuple(int(action(w, v) == x) for w in ("BBBAA", "ABBBAA"))
    assert values == (int(target == x), int(target == v))
    print("Dimension", n, "restricted nullity", len(k) - len(D),
          "B leaves H invariant", not escaped, "two readouts", values)


def check():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for args in ((3,), (4,), (5, 1), (5, 0)):
        check_module(*args)
    for middle in ((1, 1, 1), (2, 1, 1, 1)):
        n = realize((2,) + middle + (2, 2, 6, 14, 28))
        print("Checking input times 0 to 100 for", n)
        for _ in range(101):
            assert not free(n)
            n = add(n)


if __name__ == "__main__":
    check()
