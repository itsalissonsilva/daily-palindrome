"""Replay a proposed mixed-seam renewal by decimal digit addition.

From the repository root run python -B -m research.check_seam_witness candidate.json
or use --control to replay the known finite trajectory and detect its failure.
"""
import json
import sys
from pathlib import Path

from .mixed_seam import renewal

CENTERS = (
    (11, 14, 12, 14, 11), (18, 5, 10, 5, 18),
    (15, 5, 18, 5, 15), (13, 8, 4, 8, 13),
    (7, 4, 6, 4, 7), (0, 13, 8, 13, 0),
    (3, 13, 0, 13, 3), (5, 10, 14, 10, 5),
)
BLOCK = [9, *CENTERS[0], 9, *CENTERS[4]]


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sums(digits):
    return [x+y for x, y in zip(digits, reversed(digits))]


def add_reverse(digits):
    carry, out = 0, []
    for x, y in zip(reversed(digits), digits):
        carry, digit = divmod(x+y+carry, 10)
        out.append(digit)
    if carry:
        out.append(carry)
    return out[::-1]


def replay(prefix, frames):
    row = prefix + [9, *CENTERS[0], 9] + prefix[::-1]
    digits = [(x+int(i < len(row)//2))//2 for i, x in enumerate(row)]
    require(sums(digits) == row and digits[0] > 0, "invalid split")
    seed = ''.join(map(str, digits))
    for t in range(frames):
        j = len(prefix)+t
        p = sums(digits)
        c = CENTERS[t % 8]
        require(p[j:j+7] == [9, *c, 9], f"frame {t} center")
        require((p[j-1]-9)*(c[0]-9) < 0, f"frame {t} polarity")
        for offset in range(4):
            old = len(digits)
            grow = offset % 2 == 0
            require(digits[0]+digits[-1] == (17 if grow else 8),
                    f"frame {t} offset {offset} edge")
            digits = add_reverse(digits)
            require(len(digits) == old+int(grow), f"frame {t} offset {offset} width")
            require(digits != digits[::-1], f"palindrome after {4*t+offset+1}")
            if offset == 2:
                q = sums(digits)
                require(mixed(q, j+1), f"frame {t} closing mixed 9")
    return seed, sums(digits)


def mixed(q, j):
    if q[j] != 9:
        return False
    a = next((v for v in reversed(q[:j]) if v != 9), 0)
    b = next((v for v in q[j+1:] if v != 9), 0)
    return (a-9)*(b-9) < 0


def verify(data):
    a, frames = data["prefix"], data["frames"]
    require(type(frames) is int and frames > 0 and frames % 24 == 0, "frames")
    require(type(data["b"]) is int and 24*data["b"] == frames, "b")
    require(isinstance(a, list) and a and a[0] == 17 and
            all(type(x) is int and 0 <= x <= 18 for x in a), "mirror sums")
    seeds = []
    for extra in (0, 1):
        start = a+BLOCK*extra
        seed, end = replay(start, frames)
        goal = start+BLOCK*(frames//12)
        require(end == goal+[9, *CENTERS[0], 9]+goal[::-1], "return mismatch")
        seeds.append(seed)
    require(renewal(a, frames), "project verifier rejected candidate")
    if "seed" in data:
        require(data["seed"] == seeds[0], "seed differs from canonical split")
    return {"frames": frames, "prefix_length": len(a), "seed": seeds[0],
            "replay": "passed with zero and one extra block"}


def control():
    from .mixed_seam import finite_prefix
    a = finite_prefix()
    seed, end = replay(a, 24)
    goal = a+BLOCK*2
    bad = [i for i, x in enumerate(goal) if x != end[i]]
    require((len(seed), len(bad), bad[0]) == (373, 72, 42), "control return")
    replay(a, 86)
    try:
        replay(a, 87)
    except ValueError as error:
        require(str(error) == "frame 86 polarity", str(error))
    else:
        raise ValueError("control lasted too long")
    print("Control OK. 344 additions, 72 prefix mismatches at frame 24, polarity fails at frame 86.")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("Supply a JSON file or --control")
    if sys.argv[1] == "--control":
        control()
    else:
        print(json.dumps(verify(json.loads(Path(sys.argv[1]).read_text(encoding="utf-8-sig")))))
