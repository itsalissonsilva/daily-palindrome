"""Run from any directory with Python 3.11+ and no third-party packages."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

from arithmetic.rewriting import audit
from certificates.blocks import binary_phases, controls, no_root, require, verify
from experiments.prefix import examples, survey
from experiments.six import check as six_checks

ROOT = Path(__file__).resolve().parent


def decimal_obstruction(entry_limit=1024, phase_limit=1024):
    # With p phases, the width increments at distance p must be constant
    # from entry on. One observed mismatch at or after the latest allowed
    # entry excludes every earlier entry for the same p.
    n = 196
    stop = entry_limit + 2*phase_limit
    widths = []
    for t in range(stop + 1):
        s = str(n)
        require(s != s[::-1], "decimal hit at step " + str(t))
        widths.append(len(s))
        n += int(s[::-1])
    mismatches = []
    for p in range(1, phase_limit+1):
        start = entry_limit
        delta = widths[start+p] - widths[start]
        mismatch = next((i for i in range(start+1, stop-p+1)
                         if widths[i+p] - widths[i] != delta), None)
        require(mismatch is not None, f"period {p} needs more tests")
        mismatches.append(mismatch)
    return dict(seed=196, last_index=stop, last_width=widths[-1],
                entry_limit=entry_limit, phases_excluded_through=phase_limit,
                latest_second_witness=max(mismatches), status="unresolved")


def negative_tests():
    def reject(reason, *args, **kwargs):
        try:
            verify(*args, **kwargs)
        except ValueError as err:
            require(str(err) == reason, f"wrong rejection reason {err}")
            return
        raise AssertionError(reason)

    phases = binary_phases()
    reject("wrong entry", 2, phases, start=181)
    reject("incorrect reverse-add edge", 2, phases[:-1], start=180)
    reject("noncanonical word", 2, [[((0, 1), False)]], start=1)
    reject("palindrome phase", 10, [[((1, 2, 1), False)]], start=121)
    reject("palindrome phase", 2, iter([[((1,), False)]]), start=1)
    reject("branch depends on t", 2, [[((1, 1), False), ((0,), True)]], start=3,
           affine=((1, 0), (6, 3)))
    reject("hits 1", 2, [[((1,), False)]], start=1, affine=((1, 0), (1, 1)))
    require(not no_root((0, -(2**100), 1), 2), "missed late root")
    require(no_root((-3, 1), 2), "excluded nonsampled root")
    return 9


def check_known_cycles():
    for a, b, orbit in [(1, 3, [3]), (3, 3, [3, 6]),
                        (5, 1, [13, 33, 83, 208, 104, 52, 26])]:
        words = [[(tuple(map(int, format(n, "b"))), False)] for n in orbit]
        verify(2, words, start=orbit[0], affine=((1, 0), (a, (a+b)//2)))
    return 3


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare with saved data")
    parser.add_argument("--all", action="store_true", help="also run all topic scripts")
    opt = parser.parse_args()
    require(__debug__, "run without -O")
    data = {"controls": controls(), "exact_cycle_checks": check_known_cycles(),
            "guard_regressions": negative_tests(), "rewriting": audit(),
            "base_six": six_checks(), "profiles": examples(),
            "prefix_maps": [survey(q) for q in (2, 3, 4)],
            "longer_words": survey(4, 3), "decimal": decimal_obstruction()}
    path = ROOT / "experiments" / "results.json"
    report = json.dumps(data, indent=2, sort_keys=True) + "\n"
    if opt.check:
        require(report == path.read_text(encoding="utf-8"), "summary differs")
    else:
        path.write_text(report, encoding="utf-8", newline="\n")
    print("Verified", sum(p["maps"] for p in data["prefix_maps"]),
          "small maps and", data["longer_words"]["maps"], "base-four maps")
    print("Decimal width test", data["decimal"])
    if opt.all:
        for name in ("magic", "reverse_add", "collatz", "experiments"):
            script = "progressions.py" if name == "experiments" else "main.py"
            cmd = [sys.executable, "-B", str(ROOT / name / script)]
            if name == "magic":
                if not opt.check:
                    cmd.append("--write")
            elif opt.check:
                cmd.append("--check")
            subprocess.run(cmd, cwd=ROOT, check=True)


if __name__ == "__main__":
    main()
