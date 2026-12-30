"""Verify a supplied finite proof against its rule table, independently of model.py."""
from itertools import product
import json
from pathlib import Path


def need(cond):
    if not cond:
        raise ValueError("invalid certificate")


def verify(record, expected=None):
    table = record["rules"]
    if expected is not None:
        need(json.loads(json.dumps(table)) == json.loads(json.dumps(expected)))
    size, trans = table["states"], table["delta"]
    controls = range(size)
    digits = range(len(trans[0]))
    types = range(len(trans))
    need(size > 0 and len(digits) >= 2)
    for z, row in enumerate(trans):
        need(len(row) == len(digits))
        for d, y in enumerate(row):
            need(y in types and (y == 0) == (z == d == 0))
    known = {0}
    for _ in types:
        known |= {trans[z][d] for d in digits for z in known}
    need(known == set(types))
    rules = {tuple(h): choices for h, choices in table["rules"]}
    need(len(rules) == len(table["rules"]) and set(rules) == set(product(controls, digits, types)))
    for h, choices in rules.items():
        need(choices)
        for r, word in choices:
            need(r in controls and all(d in digits for d in word))
            if h[1:] == (0, 0):
                need(not word and r == h[0])

    def summary(word, z):
        for d in reversed(word):
            z = trans[z][d]
        return z

    def letters(h, i):
        need(h in rules and 0 <= i < len(rules[h]))
        r, s = rules[h][i]
        return r, [(d, summary(s[j+1:], h[2])) for j, d in enumerate(s)]

    if record["kind"] == "strong":
        rows = {tuple(h): dict(w) for h, w in record["rows"]}
        need(len(rows) == len(record["rows"]) and rows.keys() == rules.keys())
        for h, row in rows.items():
            need(row and all(t in controls and type(v) is int and v >= 0
                             for t, v in row.items()))
            computed = {}
            for i in range(len(rules[h])):
                r, word = letters(h, i)
                states = {r: int(h[1:] != (0, 0))}
                for d, z in word:
                    dest = {}
                    for s, v in states.items():
                        for t, extra in rows[s, d, z].items():
                            dest[t] = max(dest.get(t, -1), v+extra)
                    states = dest
                for t, v in states.items():
                    computed[t] = max(computed.get(t, -1), v)
            need(row == computed)
        return True

    need(record["kind"] in ("cycle", "escape"))
    verified = set()

    def path_valid(word, r, states):
        need(len(states) == len(word)+1 and states[0] == r)
        for j, (d, z) in enumerate(word):
            need(((states[j], d, z), states[j+1]) in verified)

    for h, t, i, path in record["facts"]:
        h = tuple(h)
        r, word = letters(h, i)
        path_valid(word, r, path)
        need(t == path[-1])
        verified.add((h, t))
    cycle, tail = record["cycle"], record["tail"]
    need(cycle and all(d in digits for d in tail) and (not tail or tail[-1]))
    need(summary(tail, 0) == cycle[0][0][2])
    grows = False
    for j, (h, i, path) in enumerate(cycle):
        h = tuple(h)
        need(h[1:] != (0, 0))
        r, word = letters(h, i)
        k = len(path)-1
        need(0 <= k < len(word))
        grows |= h[2] != 0 and k+1 < len(word)
        path_valid(word[:k], r, path)
        need((path[-1], *word[k]) == tuple(cycle[(j+1) % len(cycle)][0]))
    need(grows == (record["kind"] == "escape"))
    return True


if __name__ == "__main__":
    data = json.loads(Path(__file__).with_name("results.json").read_text(encoding="utf-8"))
    for name, proof in data["certificates"].items():
        verify(proof)
        print(name, proof["kind"])
