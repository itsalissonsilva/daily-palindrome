"""Yolcu, Aaronson and Heule's rule system T, with a canonical scheduler."""
from itertools import product

from certificates.blocks import require

DYNAMIC = {"f.": ".", "t.": "2."}
AUX = {"f0": "0f", "f1": "0t", "f2": "1f",
       "t0": "1t", "t1": "2f", "t2": "2t",
       "/0": "/t", "/1": "/ff", "/2": "/ft"}


def encode(n):
    require(n >= 1, "positive input")
    return "/" + format(n, "b")[1:].translate(str.maketrans("01", "ft")) + "."


def decode(word):
    v = 1
    for c in word[1:-1]:
        if c in "ft":
            v = 2*v + (c == "t")
        else:
            v = 3*v + int(c)
    return v


def rewrite(word):
    if word == "/.":
        return None
    word = word[:-2] + DYNAMIC[word[-2:]]
    # One new ternary digit at most. Bubble it to the left boundary.
    pos = len(word) - 2
    while pos > 0 and word[pos] in "012":
        word = word[:pos-1] + AUX[word[pos-1:pos+1]] + word[pos+1:]
        pos -= 1
    return word


def audit():
    require(rewrite(encode(1)) is None, "terminal guard")
    for n in range(2, 4097):
        target = n//2 if n % 2 == 0 else (3*n+1)//2
        require(rewrite(encode(n)) == encode(target), "scheduled rewrite")
    # All applicable positions, not only the normalized schedule.
    edges = 0
    for k in range(6):
        for body in product("ft012", repeat=k):
            s = "/" + "".join(body) + "."
            x = decode(s)
            for i in range(len(s)-1):
                lhs = s[i:i+2]
                if lhs in AUX:
                    dest, target = AUX[lhs], x
                elif lhs in DYNAMIC:
                    dest = DYNAMIC[lhs]
                    target = x//2 if x % 2 == 0 else (3*x+1)//2
                else:
                    continue
                require(decode(s[:i]+dest+s[i+2:]) == target, "mixed rewrite")
                edges += 1
    return {"binary_inputs": 4096, "mixed_max_body_length": 5,
            "mixed_words": sum(5**k for k in range(6)), "mixed_edges": edges}
