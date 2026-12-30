"""Exact dynamics of the phase-indexed mixed-seam prefix with terminal tiles removed."""
from dataclasses import dataclass
from itertools import zip_longest

from .mixed_seam import CYCLE, cap, finite_prefix, requirement


def tile(t):
    return (9, *CYCLE[t % 8][0], 9, *CYCLE[(t+4) % 8][0])


def split(a, t=0):
    a, p = tuple(a), tile(t)
    if not a or a[0] != 17 or any(not 0 <= x <= 18 for x in a):
        raise ValueError("illegal physical prefix")
    j = len(a)
    while j >= 12 and a[j-12:j] == p:
        j -= 12
    return a[:j], (len(a)-j)//12


def physical(a, t):
    try:
        return tuple(cap(list(a), t))
    except ValueError:
        return None


@dataclass(frozen=True)
class Edge:
    core: tuple
    change: int
    empty_ok: bool


def edge(b, t):
    """Add one temporary tile. It is charged back in the counter update."""
    b = tuple(b)
    if split(b,t)[1]:
        raise ValueError("use a reduced input")
    p = physical(b+tile(t), t)
    if p is None:
        return None
    c, j = split(p, t+1)
    short = physical(b, t)
    if short is not None:
        assert p == short + tile(t+1) and j >= 1
    return Edge(c, j-1, short is not None)


def step(b, k, t):
    e = edge(b, t)
    if k < 0 or e is None or (not k and not e.empty_ok):
        return None
    return e.core, k+e.change


@dataclass(frozen=True)
class Segment:
    core: tuple
    change: int
    need: int


def block(b, t=0, frames=24):
    """Summarize every starting counter by the minimum enabling counter."""
    if frames < 0:
        raise ValueError("negative frame count")
    offset = need = 0
    for j in range(t, t+frames):
        e = edge(b, j)
        if e is None:
            return None
        need = max(need, int(not e.empty_ok)-offset)
        offset += e.change
        b = e.core
    return Segment(tuple(b), offset, need)


# Streaming recognizer of a legal prefix with the final core letter marked.
# The state is the length of the longest suffix matching a prefix of I,
# or a negative index -(1+next tile position) after the unique mark.
def boundary_state(q, letter, p):
    if q is None:
        return 0 if letter[0] == 17 and not letter[1] else (
            -1 if letter == (17, True) else False)
    if q is False:
        return False
    d, mark = letter
    if not 0 <= d <= 18:
        return False
    if q < 0:
        j = -q-1
        return False if mark or d != p[j] else -1-(j+1)%12
    s = p[:q]+(d,)
    n = max(i for i in range(13) if i == 0 or s[-i:] == p[:i])
    if mark:
        return False if n == 12 else -1
    return n


def marked(a, t=0):
    stop = len(split(a,t)[0])-1
    return tuple((x,i == stop) for i,x in enumerate(a))


def compare_stream(x, y, t=0, u=0):
    """Right-padded comparison of D(x) and D(y) on marked input streams."""
    q = r = None
    result = 0
    for a,b in zip_longest(x,y):
        if a is not None:
            q = boundary_state(q, a, tile(t))
        if b is not None:
            r = boundary_state(r, b, tile(u))
        if q is False or r is False:
            raise ValueError("invalid marked word")
        if not result:
            result = int(b is not None and b[1])-int(a is not None and a[1])
    if q != -1 or r != -1:
        raise ValueError("missing boundary or incomplete tile")
    return result


# A GS pipeline. At each position guess the two reverse incoming bits.
# State stores the forward inputs, required reverse outputs and prior code.
START = (0,1,0,0,0)


def stage(state, a, forced=None, terminal=None):
    f,r,F,R,prev = state
    for rev in (0,1):
        if terminal is not None and rev != terminal[0]:
            continue
        if (a+rev)//10 != r:
            continue
        g = (a+f)//10
        code = a+g-10*r
        q = prev+a+r-10*g if forced is None else forced
        if not 0 <= q <= 18:
            continue
        for back in (0,1):
            if terminal is not None and back != terminal[1]:
                continue
            if (q+back)//10 != R:
                continue
            y = (q+F)%10 + (q+back)%10
            yield (g,rev,(q+F)//10,back,code), y


def frame_graph(pairs, t=0):
    """Exact synchronized NFA for (a, cap(a,t)). Final letter reads (None,y)."""
    h,target,bit = requirement(t)
    mid = int(CYCLE[t%8][2][0] > 9)
    live = {(START,START)}
    first = True
    done = False
    last = None
    for x,y in pairs:
        if done or y is None or not 0 <= y <= 18:
            return False
        if x is None:
            if last is None or last == 9 or int(last>9) != h:
                return False
            end = last+10 if last < 9 else last-10
            for s,r in live:
                for back in (0,1):
                    if (end+back)//10 != s[3] or back != h:
                        continue
                    b = (end+s[2])%10 + (end+back)%10
                    for z,c in stage(r,b,terminal=(mid,1-bit)):
                        if z[4] == target and z[2] == bit and c == y:
                            done = True
            continue
        if not 0 <= x <= 18 or (first and (x != 17 or y != 17)):
            return False
        nxt = set()
        for s,r in live:
            for ss,b in stage(s,x):
                if first and b != 17:
                    continue
                for rr,c in stage(r,b):
                    if y == c:
                        nxt.add((ss,rr))
        if not nxt:
            return False
        live, last, first = nxt, x, False
    return done


def check_path(a, frames, t=0):
    """Compare the counter and streaming models to the original cap."""
    a = tuple(a)
    b,k = split(a,t)
    trace = [(len(b), k)]
    for j in range(t,t+frames):
        out = physical(a,j)
        result = step(b,k,j)
        if result is None:
            assert out is None
            break
        b,k = result
        assert out == b + tile(j+1)*k
        assert frame_graph(zip_longest(a,out),j)
        a = out
        trace.append((len(b),k))
    return trace


if __name__ == "__main__":
    x = finite_prefix(5)
    print("D and tile count at 24-frame checkpoints", check_path(x,96)[::24])
    b, k = split(x)
    for i in range(4):
        z = block(b)
        print(i, len(b), len(z.core), z.need, z.change)
        b = z.core
