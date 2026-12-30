"""Reproduce the nine-column split with python -B -m research.prefix_split."""
from agents.dynamics import palindrome, predecessors, step
from research.prefix_replay import forward


def split():
    # A hit starting 112 must be carry-free (see PrefixFamily.lean).
    for d in range(10):
        layer = {(1, 1, 2, 9, 9, 5, 4, 1, d)}
        counts = [1]
        for _ in range(5):
            previous = set()
            for row in layer:
                for p in predecessors(row):
                    if not any(tuple(forward(p, bit)[0]) == row for bit in (0, 1)):
                        raise ValueError((p, row))
                    previous.add(p)
            layer = previous
            counts.append(len(layer))
        yield d, counts


if __name__ == "__main__":
    for digit, layers in split():
        print(f"11299541{digit}", layers)
    x = 196
    for t in range(19):
        if palindrome(x) or (t == 13 and len(str(x)) != 9):
            raise ValueError((t, x))
        x = step(x)
    print("No hits through t=18. Width nine at t=13.")
