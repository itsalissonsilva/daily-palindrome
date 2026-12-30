"""Exact template contraction, cancellation clauses and orbit controls."""
import argparse
from itertools import product
import json
from pathlib import Path

OUT = Path(__file__).with_name("results.json")
# Tokens X,Y denote powers of individual bits with independent counts.
PATTERNS = ("1011X0100Y", "11X1000Y01", "1011X0100Y0", "1100X101Y01")
BITS = ("10", "01", "10", "01")


def check(test, label):
    if not test:
        raise ValueError(label)


def render(p, i, j):
    a, b = BITS[p]
    return PATTERNS[p].replace("X", a*i).replace("Y", b*j)


def coefficients(p, reverse=False):
    """Coefficients of 1, 2^i, 2^j and 2^(i+j), obtained by concatenation."""
    pattern = PATTERNS[p]
    terms = [0]*4
    for token in pattern[::-1] if reverse else pattern:
        if token in "01":
            terms = [2*c for c in terms]
            terms[0] += int(token)
        else:
            which = "XY".index(token)
            mask = 1 << which
            bit = int(BITS[p][which])
            terms[0] += bit
            check(all(not c or not (k & mask) for k, c in enumerate(terms)),
                  "repeated variable")
            terms = [terms[k ^ mask] if k & mask else 0 for k in range(4)]
            terms[0] -= bit
    return terms


def evaluate(c, i, j):
    return c[0] + (c[1] << i) + (c[2] << j) + (c[3] << (i+j))


def clauses(base, coefficients):
    """Disjunction of clauses of equalities e[j] = e[i] + gap.

    The input is sum(c[i] * base**e[i]) = 0 with integer coefficients.
    Enumerate a possible first and second term in increasing exponent order.
    No order guards are needed since a merge preserves equality in both
    directions whenever its recorded exponent difference holds.
    """
    check(type(base) is int and base >= 2, "invalid base")
    check(all(type(c) is int for c in coefficients), "noninteger coefficient")
    terms = {i: c for i, c in enumerate(coefficients) if c}

    def solve(active):
        if not active:
            yield ()
            return
        if min(active.values()) > 0 or max(active.values()) < 0:
            return
        for i, c in active.items():
            part, gap = c, 0
            while True:
                for j in active:
                    if i == j:
                        continue
                    remaining = active.copy()
                    del remaining[i]
                    remaining[j] += part
                    if remaining[j] == 0:
                        del remaining[j]
                    for clause in solve(remaining):
                        yield ((i, j, gap),) + clause
                if part % base:
                    break
                part //= base
                gap += 1
    return list(solve(terms))


def offsets(clause):
    """For three terms every successful merge tree connects all variables."""
    labels = {0: 0}
    for _ in range(2):
        for i, j, gap in clause:
            if i in labels:
                labels[j] = labels[i] + gap
            elif j in labels:
                labels[i] = labels[j] - gap
    check(set(labels) == {0, 1, 2}, "disconnected offsets")
    check(all(labels[j] == labels[i] + g for i, j, g in clause), "inconsistent")
    return labels[1], labels[2]


def binary():
    results = []
    polygons = [coefficients(p) for p in range(4)]
    for p in range(4):
        f, r = polygons[p], coefficients(p, reverse=True)
        nxt = (p + 1) % 4
        out = polygons[nxt]
        total = [x+y for x, y in zip(f, r)]
        # Divide by 2^(i+j). Each lower monomial is now in (0,1].
        lo = total[3] + sum(min(x, 0) for x in total[:3])
        hi = total[3] + sum(max(x, 0) for x in total[:3])
        width = lo.bit_length()
        check(lo > 0 and hi.bit_length() == width, "ambiguous width")
        delta = width - len(render(nxt, 0, 0))
        check(delta >= 0 and total[3] == out[3] << delta, "high term")
        check(total[0] == out[0] and not out[1], "unexpected extra term")
        coeff = [total[1], total[2], -out[2]]
        equations = clauses(2, coeff)
        shifts = {offsets(c) for c in equations}
        shift = int(p == 3)
        check(shifts == {(0, shift)} and delta == 2*shift, "extra solution")
        results.append(dict(word=PATTERNS[p], bits=BITS[p], forward=f, reverse=r,
                            normalized_bounds=[lo, hi], width_offset=delta,
                            coefficients_i_j_l=coeff, clauses=len(equations),
                            unique_offsets_j_k_l=[0, shift, shift]))
    tests = 0
    for p, i, j in product(range(4), range(13), range(13)):
        word = render(p, i, j)
        x, rev = int(word, 2), int(word[::-1], 2)
        check(x == evaluate(polygons[p], i, j), "forward contraction")
        check(rev == evaluate(results[p]["reverse"], i, j), "reverse contraction")
        actual = bin(x + rev)[2:]
        d = int(p == 3)
        for k, ell in product(range(14), repeat=2):
            match = actual == render((p + 1) % 4, k, ell)
            check(match == (i == j and k == ell == i+d), "edge disagreement")
            tests += 1
    return {"phases": results, "independent_edge_tests": tests}


def cancellation_checks():
    count = 0
    for base, c in product((2, 3, 6, 10), product((-3, 0, 1, 2), repeat=4)):
        dnf = clauses(base, c)
        for e in product(range(4), repeat=4):
            direct = sum(v * base**k for v, k in zip(c, e)) == 0
            accepted = any(all(e[j] == e[i]+g for i, j, g in case) for case in dnf)
            check(direct == accepted, "cancellation disagreement")
            count += 1
    return count


def examples():
    # Two-counter triangle on binary words 1 0^i 1 0^j.
    x, i, j = 3, 0, 0
    triangle = []
    for t in range(4096):
        check(x == int("1"+"0"*i+"1"+"0"*j, 2), "triangle")
        check(t == (i+j)*(i+j+1)//2+j, "clock")
        if t < 12:
            triangle.append(x)
        low = x & -x
        x = 4*low + 1 if x == 3*low else x + low
        i, j = (j+1, 0) if not i else (i-1, j+1)
    # One substitution on a word, with output code A -> 1.
    x, word, sample = 3, "A1", []
    for t in range(128):
        bits = word.replace("A", "1")
        check(x == int(bits, 2), "substitution")
        check(bits == "1" + "".join("1"+"0"*k for k in range(t+1)), "runs")
        if t < 6:
            sample.append(x)
        low = x & -x
        x = (4*x+2)*low
        word = "".join({"A": "A1", "1": "10", "0": "0"}[a] for a in word)
    return dict(triangle_start=triangle, triangle_verified=4096,
                substitution_start=sample, substitution_verified=128)


def run():
    return {"binary": binary(), "clause_tests": cancellation_checks(),
            "separations": examples()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="Compare with saved results")
    args = parser.parse_args()
    payload = json.dumps(run(), sort_keys=True, indent=2) + "\n"
    if args.check:
        check(payload == OUT.read_text(encoding="utf-8"), "results.json differs")
    else:
        OUT.write_text(payload, encoding="utf-8", newline="\n")
    print("Verified the four independent binary edges and two language separations")


if __name__ == "__main__":
    main()
