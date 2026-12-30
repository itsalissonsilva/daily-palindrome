"""Prune phase-zero returns by decoding the last stay from its right end."""
from functools import cache
from itertools import product
from collections import Counter
from .mixed_seam import requirement, CYCLE
from .seam_linear import TILE
from .return_csp import CACHE, tau
from .return_graph import decode
import hashlib
import sys
import json

@cache
def options(u, F, R, y):
    left = (y & 1) ^ R
    out = []
    for H in (0,1):
        q = (y-left-R)//2+5*(F+H)
        v = q-tau(u)
        if (0 <= q <= 18 and (q+left)//10 == F and (q+R)//10 == H
                and -1 <= v <= 10):
            out.append((v,left,H))
    return tuple(out)


@cache
def scan_one(states, y):
    return frozenset(o for s in states for o in options(*s, y))


def consume(states, word, step=scan_one):
    for y in reversed(word):
        states = step(states,y)
        if not states:
            break
    return states


def end(phase=0):
    _, target, bit = requirement(phase-1)
    return frozenset([(target,bit,1-bit)])


def tile(phase):
    return [9]+CYCLE[phase%8][0]+[9]+CYCLE[(phase+4)%8][0]


def table_words(phase):
    buf = (CACHE/f"rightdp10_p{phase}.bin").read_bytes()
    info = json.loads((CACHE/"tables_manifest.json").read_text())["rightdp10"]
    if sys.byteorder != "little" or hashlib.sha256(buf).hexdigest()!=info["sha256"][str(phase)]:
        raise ValueError("Unrecognized suffix table")
    return memoryview(buf).cast('Q')


def filtered(phase, packed, step=scan_one, states=None):
    if states is None:
        states = consume(end(phase),tile(phase)*2)
    # Each suffix word is units-first, so the scanned end is the least significant.
    base=19**4
    @cache
    def block(x):
        return consume(states,decode(x,4),step)
    for code in packed:
        head,tail = divmod(code,base)
        s=block(tail)
        if not s:
            continue
        for _ in range(6):
            head,y = divmod(head,19)
            s=step(s,y)
            if not s:
                break
        if s:
            yield code


def report(phase=0):
    words=table_words(phase)
    counts=Counter()
    for k in filtered(phase,words):
        counts[k%19**4]+=1
    return dict(phase=phase, before=len(words),after=sum(counts.values()),
                last_four=[(decode(k,4),v) for k,v in sorted(counts.items())])


if __name__=="__main__":
    for i in range(8):
        print(i, end(i), consume(end(i),tile(i)),flush=True)
    for triple in product((6,15),(4,13),(7,)):
        print(triple,consume(end(),list(triple)+TILE*2),flush=True)
    print(json.dumps(report()),flush=True)
