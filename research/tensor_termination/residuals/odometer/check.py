"""Read-only replay of the two odometer simulations and section identities."""
from itertools import product
from pathlib import Path
import json
import re
import sys


def require(condition, error):
    if not condition:
        raise ValueError(error)


def transduce(word, exponent, sign):
    """Return both output and the residual exponent after the supplied prefix."""
    bits = []
    for d in word:
        if d == "2":
            bits.append(d)
            exponent = 0
        else:
            q, b = divmod(int(d)+exponent, 2)
            bits.append(str(b))
            exponent = sign*q
    return "".join(bits), exponent


def check_actions():
    cases = 0
    for sign, size in product((1, -1), range(6)):
        for text in product("012", repeat=size):
            w = "".join(text)
            payload, marker, rest = w.partition("2")
            L = len(payload)
            modulus = 1 << L

            def value(bits):
                return sum(int(d)*(2*sign)**k for k, d in enumerate(bits))

            for power in range(-8, 9):
                out, residual = transduce(w, power, sign)
                require(value(out[:L]) % modulus == (value(payload)+power) % modulus,
                        "wrong translation")
                require(out[L:] == marker+rest, "fence")
                require(transduce(out, -power, sign)[0] == w, "inverse")
                # Recoding by (0,1,2) -> (1,2,0) preserves canonicality.
                require(w.endswith("2") == out.endswith("2"), "ternary recoding")
                require(abs(residual) <= (abs(power)+(1 << size)-1) >> size,
                        "contraction")
                for q in (-3, 1):
                    y, section = transduce(out, q, sign)
                    require((y, section+residual) == transduce(w, power+q, sign),
                            "composition")
                cases += 1
    return cases


def valid_mask(mask, signed):
    return re.fullmatch("(00)*100(00)*" if signed else "0*10*", mask) is not None


def mask(i, j, signed):
    return ("00"*i+"100"+"00"*j) if signed else ("0"*i+"1"+"0"*j)


def encode(i, j, kind):
    return "0"+mask(i, j, kind != "ordinary")+("1" if kind == "binary" else "2")


SIGNED = {
    "stay": ["01", ""], "plus": ["0"], "minus": ["01", "0", "0", ""],
    "push_low_zero": ["01", "0"], "pop_low_zero": ["", "01", ""]}


class Run:
    """Every signed microstep uses the same generator on the old suffix."""

    def __init__(self, kind, w):
        self.kind = kind
        self.signed = kind != "ordinary"
        self.w = w
        self.steps = 0

    def emit(self, u, power=1):
        require(len(u) <= 2 and self.w, "bad head operation")
        require(not self.signed or power == 1, "unavailable signed operation")
        z, _ = transduce(self.w[1:], power, -1 if self.signed else 1)
        self.w = u + z
        require(self.w.endswith("1" if self.kind == "binary" else "2"), "trimming")
        self.steps += 1

    def macro(self, name, u, power=0):
        if self.signed:
            for prefix in SIGNED[name]:
                self.emit(prefix)
        else:
            self.emit(u, power)

    def move(self, direction):
        self.macro("minus" if direction < 0 else "plus", "0", direction)

    def instruction(self, target, inc):
        payload = self.w[1:-1]
        require(self.w[0] == "0" and valid_mask(payload, self.signed), "entry")
        width = 2 if self.signed else 1
        zero = payload.startswith("1") if not target else (
            payload.endswith("100") if self.signed else payload.endswith("1"))
        if zero and not inc:
            self.macro("stay", "0")
            return False
        if inc:
            for _ in range(width):
                self.macro("push_low_zero", "00")
        if target:
            for _ in range(1 << (len(self.w)-2)):
                self.move(-1 if inc else 1)
                if valid_mask(self.w[1:-1], self.signed):
                    break
            else:
                raise ValueError("missing marker")
        if not inc:
            for _ in range(width):
                require(self.w.startswith("00"), "pop")
                self.macro("pop_low_zero", "")
        return None if inc else True


def check_instructions(kind):
    cases = elapsed = 0
    maxima = {}
    for i, j, c, inc in product(range(6), range(6), range(2), (False, True)):
        run = Run(kind, encode(i, j, kind))
        outcome = run.instruction(c, inc)
        expected = [i, j]
        nonzero = expected[c] != 0
        expected[c] += 1 if inc else -int(nonzero)
        require(outcome == (None if inc else nonzero), "branch")
        require(run.w == encode(*expected, kind), "counter update")
        if run.signed:
            predicted = (2 if not inc and not nonzero else
                         (4 if inc else 6) + c*(4 if inc else 1)*3*4**i)
        else:
            predicted = 1 if not inc and not nonzero else 1+c*2**i
        require(run.steps == predicted, "instruction duration")
        name = ("inc" if inc else "dec")+str(c)
        maxima[name] = max(maxima.get(name, 0), run.steps)
        elapsed += run.steps
        cases += 1
    return dict(instructions=cases, microsteps=elapsed, maximum_steps=maxima)


def check_scans(kind):
    """A scan is a do-while loop. Check all possible inputs at selected widths."""
    signed = kind != "ordinary"
    widths = (3, 5, 7, 9) if signed else tuple(range(1, 10))
    good = stopped = most = 0
    for L, direction in product(widths, (-1, 1)):
        outcomes = {}
        for bits in product("01", repeat=L):
            w = "0"+"".join(bits)+("1" if kind == "binary" else "2")
            run = Run(kind, w)
            try:
                run.move(direction)
            except ValueError as error:
                if str(error) != "trimming" or kind != "binary":
                    raise
                outcomes[w] = None
                continue
            require(len(run.w) == L+2 and run.w[0] == "0", "scan format")
            outcomes[w] = run.w
        for w in outcomes:
            for k in range(1, (1 << L)+1):
                w = outcomes[w]
                if w is None:
                    stopped += 1
                    break
                if valid_mask(w[1:-1], signed):
                    good += 1
                    break
            else:
                raise ValueError("spurious infinite scan")
            most = max(most, k)
    return dict(widths=widths, reached_mask=good, guard_stops=stopped,
                longest_scan=most)


def run():
    result = {"action_tests": check_actions(), "signed_macros": SIGNED}
    for kind in ("ordinary", "signed", "binary"):
        result[kind] = {"updates": check_instructions(kind), "scans": check_scans(kind)}
    return result


if __name__ == "__main__":
    result = run()
    path = Path(__file__).with_name("results.json")
    text = json.dumps(result, indent=2, sort_keys=True)+"\n"
    if sys.argv[1:] == ["--write"]:
        path.write_text(text, encoding="utf-8", newline="\n")
    else:
        require(len(sys.argv) == 1, "unexpected argument")
        require(path.read_text(encoding="utf-8") == text, "replay mismatch")
    print(result)
