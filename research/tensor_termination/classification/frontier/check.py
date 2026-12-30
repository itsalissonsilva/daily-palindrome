"""Replay the binary reductions. The default command is read-only."""
from itertools import product
import json
from pathlib import Path
import re
import sys


def check(test, msg):
    if not test:
        raise ValueError(msg)


class Stop(Exception):
    """A failed guard stops the machine."""


def mealy(z):
    # 0 initial, 1 after an initial zero, 2 copy, four two-bit delay states.
    state = 0
    out = []
    for b in z:
        if state == 0:
            emit, state = b, 2 if b == "1" else 1
        elif state == 1:
            emit, state = "1", 2 if b == "1" else "11"
        elif state == 2:
            emit = b
        else:
            emit, state = state[0], state[1]+b
        out.append(emit)
    return "".join(out)


def step(x, prefix, op="keep"):
    if not x:
        raise Stop
    check(len(prefix) <= 2 and not set(prefix)-set("01"), "prefix")
    z = x[1:]
    if op == "reverse":
        z = z[::-1]
    elif op == "G":
        z = mealy(z)
    else:
        check(op == "keep", "action")
    w = prefix + z
    check(not w or w.endswith("1"), "unexpected normalization")
    return w


def reversal(x, side, target, inc):
    if not x.startswith("1"):
        raise Stop
    x = step(x, "")
    if not x.startswith("1"):
        raise Stop
    x = step(x, "11")
    if side != target:
        x = step(x, "1", "reverse")
    bit = "10"[target]
    if inc:
        return step(step(x, "1"+bit), "11"), None
    x = step(step(x, ""), "")
    if not x:
        raise Stop
    if x[0] == bit:
        x = step(x, "")
        if not x.startswith("1"):
            raise Stop
        return step(x, "11"), True
    return step(step(x, "1"+x[0]), "11"), False


def abstract(x, side):
    if not x.startswith("11"):
        raise Stop
    w = x[1:][::-1] if side else x[1:]
    i = (len(w)-len(w.lstrip("1")))//2
    j = 0
    while w.endswith("01"):
        j += 1
        w = w[:-2]
    return i, j, w[2*i:]


def rev_word(i, j, side):
    w = "11"*i + "1011" + "01"*j
    return "1"+(w[::-1] if side else w)


def enq_bit(w, b):
    w = step(w, "1"+b, "G")
    return step(w, "11", "G")


def drop_bit(w):
    for prefix in ("10", "10", "", "", "", ""):
        w = step(w, prefix, "G")
    return w


ALPHA = "ACBD"
BITS = {a: format(i, "02b") for i, a in enumerate(ALPHA)}
CODE = {a: b[1]+"1"+b[0]+"1" for a, b in BITS.items()}
INVERSE = {v: k for k, v in CODE.items()}


def packed(queue):
    return "11"+"".join(CODE[s] for s in queue[::-1])


def decode(w):
    if not w.startswith("11") or (len(w)-2) % 4:
        raise Stop
    try:
        return "".join(INVERSE[w[k-4:k]] for k in range(len(w), 2, -4))
    except KeyError as e:
        raise Stop from e


def emit(w, letter):
    for b in BITS[letter]:
        w = enq_bit(w, b)
    return w


def sweep(w, target, inc, start=True, seen=False):
    if start and re.fullmatch("A*CB*D", decode(w)) is None:
        raise Stop
    consumed = 0
    while True:
        if "D" not in decode(w):
            raise Stop
        head = INVERSE[w[-4:]]
        w = drop_bit(drop_bit(w))
        consumed += 1
        if inc and head == "CD"[target]:
            w = emit(w, "AB"[target])
        if not inc and head == "AB"[target] and not seen:
            seen = True
        else:
            w = emit(w, head)
        if head == "D":
            return w, None if inc else seen, consumed


def reference(i, j, target, inc):
    x = [i, j]
    success = x[target] != 0
    x[target] += 1 if inc else -int(success)
    return x[0], x[1], None if inc else success


def test_operators():
    cases = 0
    for k in range(13):
        for word in product("01", repeat=k):
            z = "".join(word)
            g = mealy(z)
            expected = "01"+("11"+z[2:])[:k-2] if z.startswith("00") else z
            check(g == expected == mealy(g) and len(g) == len(z), "G")
            if k:
                check(mealy(z[:-1]) == g[:-1], "prefix")
            cases += 1
    return cases


def test_legal():
    rev, queue = 0, 0
    for i, j, target, inc in product(range(9), range(9), range(2), (False, True)):
        a, b, outcome = reference(i, j, target, inc)
        for side in range(2):
            w, result = reversal(rev_word(i, j, side), side, target, inc)
            check((w, result) == (rev_word(a, b, target), outcome), "two ends")
            rev += 1
        w, result, consumed = sweep(packed("A"*i+"C"+"B"*j+"D"), target, inc)
        check((w, result) == (packed("A"*a+"C"+"B"*b+"D"), outcome), "queue")
        check(consumed == i+j+2, "sweep")
        queue += 1
    return {"reversal": rev, "idempotent": queue}


def test_guards():
    stops = passed = 0
    for k in range(1, 12):
        for bits in product("01", repeat=k-1):
            initial = "".join(bits)+"1"
            for side, target, inc in product(range(2), range(2), (False, True)):
                try:
                    w, outcome = reversal(initial, side, target, inc)
                except Stop:
                    stops += 1
                    continue
                i, j, middle = abstract(initial, side)
                a, b, result = reference(i, j, target, inc)
                check(abstract(w, target) == (a, b, middle) and result == outcome,
                      "unexpected malformed projection")
                passed += 1
    rejected = exited = 0
    for k in range(5):
        for queue in product(ALPHA, repeat=k):
            for target, inc, seen in product(range(2), (False, True), (False, True)):
                try:
                    w, _, consumed = sweep(packed(queue), target, inc, False, seen)
                except Stop:
                    check("D" not in queue, "unexpected sweep halt")
                    rejected += 1
                else:
                    check(consumed == queue.index("D")+1, "missing delimiter")
                    decode(w)
                    exited += 1
    return dict(reversal_passed=passed, reversal_stopped=stops,
                internal_sweep_exited=exited, internal_sweep_rejected=rejected)


def run():
    x = "11"+"11"+"01"
    history = [x]
    for prefix in ("10", "10", "", "", "", ""):
        x = step(x, prefix, "G")
        history.append(x)
    check(x == "1111", "example")
    return dict(operator_inputs=test_operators(), legal=test_legal(), guards=test_guards(),
                delay_example=history, alphabet=CODE)


if __name__ == "__main__":
    path = Path(__file__).with_name("results.json")
    result = run()
    data = json.dumps(result, sort_keys=True, indent=2) + "\n"
    if sys.argv[1:] == ["--write"]:
        path.write_text(data, encoding="utf-8", newline="\n")
    else:
        check(not sys.argv[1:], "expected no arguments or --write")
        check(path.read_text(encoding="utf-8") == data, "results differ")
    print(result)
