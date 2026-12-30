"""Compare actual decimal histories at checkpoints. No search or prefix truncation."""
from research.ordered_ancestry import CONTROL
from research.first_depth import row, step


def observations(n, end):
    for t in range(end+1):
        s = str(n)
        y = n + int(s[::-1])
        width = len(s)
        yield (len(str(y)) > width, n % 99, int(s[0])+int(s[-1]), width % 2, width)
        n = y


def check():
    # Establish that 291 is a pre-growth checkpoint whose block fails.
    n = CONTROL
    for t in range(293):
        if (max(row(n)) < 10) != (t == 292) or str(n) == str(n)[::-1]:
            raise ArithmeticError(("control", t))
        n = step(n)
    if str(n) != str(n)[::-1]:
        raise ArithmeticError("missing palindrome")
    control = list(observations(CONTROL, 292))
    real = list(observations(196, 8323))
    endpoints = {4022, 7232, 8322}
    results = []
    for end, fields, expected in [(4022, 4, 15), (7232, 2, 28), (8322, 1, 43)]:
        run = 0
        while run <= 291 and real[end-run][:fields] == control[291-run][:fields]:
            run += 1
        if run != expected or not real[end][0] or real[end+1][0]:
            raise ArithmeticError((end, run))
        if end == 4022 and real[end+1][:4] != control[292][:4]:
            raise ArithmeticError("endpoint labels")
        results.append((end, real[end][4], fields, run))
    # Check the good blocks by ordinary integer iteration through the next growth.
    n = 196
    for t in range(8323):
        if t in endpoints:
            z = step(n)
            while len(str(step(z))) == len(str(z)):
                if max(row(z)) < 10:
                    raise ArithmeticError(("unsafe", t))
                z = step(z)
        n = step(n)
    return results


if __name__ == "__main__":
    print("checkpoint, width, matching fields, consecutive transitions")
    for case in check():
        print(*case)
