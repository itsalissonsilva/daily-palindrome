"""Independent replay of P196's published finite prefix witnesses.

Run from project root with Python 3.12+. Reads only numeric arrays, never executes
remote source. Use --source for an offline Agent117RemainingCycles checkout.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
from urllib.request import urlopen

CASES = (112, 138, 164, 198, 248, 275, 398, 626, 710, 716, 790, 911, 936, 952)
URL = "https://raw.githubusercontent.com/taco-jpg/p196-algorithm/main/lean/P196/Agent117RemainingCycles/"


def forward(p, u):
    # u enters the high half from the unknown interior.
    low, high = [], []
    a, c = 0, u
    for d in p:
        a, y = divmod(d + a, 10)
        low.append(y)
    for d in reversed(p):
        c, y = divmod(d + c, 10)
        high.append(y)
    high.reverse()
    aligned = [1] + high if c else high
    return [x + y for x, y in zip(low, aligned)], (a, u, high[-1] if c else None)


def decode(text, k):
    def numbers(name):
        match = re.search(r"def " + name + r" .*?:= (\[[\d, ]*\])", text)
        if not match:
            raise ValueError(name)
        return json.loads(match[1])

    def walk(start, data):
        target = start
        rows = []
        for word in data:
            m, bit = divmod(word, 2)
            p = []
            for _ in range(k):
                m, d = divmod(m, 19)
                p.append(d)
            if m or not p[0] or forward(p, bit)[0] != target:
                raise ValueError((p, bit, target))
            rows.append((p, target))
            target = p
        if target != numbers("z"):
            raise ValueError("incorrect endpoint")
        return rows
    return walk(numbers("p0"), numbers("entryData")), walk(numbers("z"), numbers("cycleData"))


def options(p, target):
    return [edge for u in (0, 1) for out, edge in [forward(p, u)] if out == target]


def relation(p, target):
    # For each candidate deeper column sum q, record all possible next sums.
    outputs = [set() for _ in range(19)]
    for a, u, shift in options(p, target):
        for q in range(19):
            for v in (0, 1):
                if (q + v) // 10 == u:
                    outputs[q].add((q+a) % 10 + (shift if shift is not None else (q+v) % 10))
    return outputs


def shortest(rows, cyclic):
    # Every starting point. On a cycle, repeated (position, set) proves survival.
    if not rows:
        return None
    tables = [relation(*row) for row in rows]
    best = None
    for start in range(len(rows)):
        possible = frozenset(range(19))
        seen = set()
        length = 0
        while possible and (best is None or length + 1 < best["length"]):
            i = start + length
            if not cyclic and i >= len(rows):
                break
            i %= len(rows)
            if (i, possible) in seen:
                break
            seen.add((i, possible))
            possible = frozenset(q for q, ys in enumerate(tables[i]) if possible.intersection(ys))
            length += 1
        if not possible:
            path = [rows[(start+j) % len(rows)] for j in range(length)]
            best = dict(start=start, length=length, rows=[path[0][1]] + [p for p, _ in path])
    return best


def replay(case, source):
    k = 8 if case in (112, 275) else 7
    name = f"Cycle{case}_k{k}.lean"
    if source:
        data = (source / name).read_bytes()
    else:
        with urlopen(URL + name, timeout=25) as response:
            data = response.read()
    entry, cycle = decode(data.decode(), k)
    if not cycle or ''.join(map(str, (entry or cycle)[0][1][:3])) != str(case):
        raise ValueError(case)
    return dict(case=case, sha256=hashlib.sha256(data).hexdigest(), k=k,
                entry=len(entry), period=len(cycle), obstruction=shortest(cycle, True),
                entry_obstruction=shortest(entry, False) if case == 112 else None)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--source", type=Path)
    parser.add_argument("--save", type=Path)
    args = parser.parse_args()
    records = []
    for case in CASES:
        row = replay(case, args.source)
        records.append(row)
        h = row["obstruction"]
        print(case, row["entry"], row["period"], (h["start"], h["length"]) if h else None, flush=True)
    if args.save:
        args.save.write_text(json.dumps(records, indent=2) + "\n", encoding="utf-8")
