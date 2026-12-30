"""Read-only replay of the fixed-width two-track compiler."""

from pathlib import Path
from itertools import product
import json

# Decrement jumps first on success, second on zero.
PROGRAMS = {
    "immediate": [("halt",)],
    "increment": [("inc", 0, 1), ("halt",)],
    "zero_test": [("dec", 1, 0, 1), ("halt",)],
    "roundtrip_x": [("inc", 0, 1), ("dec", 0, 2, 1), ("halt",)],
    "roundtrip_y": [("inc", 1, 1), ("dec", 1, 2, 1), ("halt",)],
    "growing": [("inc", 0, 0)],
    "stationary": [("dec", 0, 1, 0), ("halt",)],
}


def compile_program(program):
    """Return the reset control and all raw instructions, including internal labels."""
    out = []

    def emit(*op):
        out.append(op)
        return len(out)-1

    def add(j, count, dst):
        for _ in range(count):
            dst = emit("plus", j, dst)
        return dst

    def transfer(j, factor, dst):
        loop = emit()
        out[loop] = ("minus", j, add(1-j, factor, loop), dst)
        return loop

    pc = [emit() for _ in program]
    reset,clear_b = emit(),emit()
    out[reset] = ("minus", 0, reset, clear_b)
    out[clear_b] = ("minus", 1, clear_b, add(0, 1, pc[0]))
    for label,op in enumerate(program):
        if op[0] == "halt":
            start = reset
        else:
            p = (2,3)[op[1]]
            if op[0] == "inc":
                start = transfer(0, 5*p, transfer(1, 1, pc[op[2]]))
            else:
                residue = [emit() for _ in range(p)]
                for r in range(p):
                    step = residue[r+1] if r+1 < p else add(1, 1, residue[0])
                    if r == 0:
                        done = transfer(1, 5, pc[op[2]])
                    else:
                        done = transfer(1, 5*p, add(0, 5*r, pc[op[3]]))
                    out[residue[r]] = ("minus", 0, step, done)
                start = residue[0]
        out[pc[label]] = ("guard", start)
    assert all(out)
    return reset, out


def step(op, a, b, size):
    if op[0] == "guard":
        return (op[1], (0,0)) if a and not b else None
    j = op[1]
    v = (a,b)[j]
    if op[0] == "plus" and v+1 == size:
        return None
    if op[0] == "minus" and v == 0:
        return op[3], (0,0)
    shift = 1 if op[0] == "plus" else -1
    return op[2], ((0,shift) if j else (shift,0))


def physical(a,b,L):
    return (0,) + tuple((v>>i)&1 for i in range(L) for v in (a,b)) + (1,)


def raw(word,delta):
    carry = list(delta)
    result = [word[0]]
    for i,x in enumerate(word[1:]):
        carry[i%2], y = divmod(x+carry[i%2],2)
        result.append(y)
    return tuple(result)


def check_arithmetic():
    count = 0
    for L in range(1,8):
        size = 1<<L
        for a,b in product(range(size), repeat=2):
            w = physical(a,b,L)
            for x,y in ((0,0),(0,1),(0,-1),(1,0),(-1,0)):
                if 0<=a+x<size and 0<=b+y<size:
                    assert raw(w,(x,y)) == physical(a+x,b+y,L)
                    count += 1
    return count


def graph_summary(program,L):
    root,code = compile_program(program)
    size = 1<<L
    count = len(code)*size*size
    succ = []
    for op in code:
        for a,b in product(range(size), repeat=2):
            nxt = step(op,a,b,size)
            if nxt is None:
                succ.append(-1)
            else:
                q,(x,y) = nxt
                assert 0<=a+x<size and 0<=b+y<size
                succ.append((q*size+a+x)*size+b+y)
    assert len(succ) == count
    status = [None]*count
    cycles = []
    for seed in range(count):
        path = {}
        v = seed
        while v!=-1 and status[v] is None and v not in path:
            path[v] = len(path)
            v = succ[v]
        if v == -1:
            depth,cyclic = 0,False
        elif v in path:
            cyc = list(path)[path[v]:]
            assert any(c//(size*size)==root for c in cyc)
            depth,cyclic = len(cyc),True
            for c in cyc:
                status[c] = (depth,cyclic)
            cycles.append(depth)
        else:
            depth,cyclic = status[v]
        for c in reversed(path):
            if status[c] is None:
                depth += 1
                status[c] = (depth,cyclic)
    assert max(d for d,_ in status) <= 128*size
    return dict(L=L, configurations=count, cycles=cycles, clean=status[root*size*size][1],
                nonterminating=sum(cyc for _,cyc in status), max_visits=max(d for d,_ in status))


def source_peak(program):
    """Reference execution of the small examples, with explicit tests for both divergent cases."""
    pc,x,y,t = 0,0,0,0
    seen = set()
    while True:
        op = program[pc]
        if op[0]=="halt":
            return 2**x * 3**y * 5**t
        if (pc,x,y) in seen or (op[0]=="inc" and op[2]==pc):
            return None
        seen.add((pc,x,y))
        v = [x,y]
        if op[0]=="inc":
            v[op[1]] += 1
            pc = op[2]
        elif v[op[1]]:
            v[op[1]] -= 1
            pc = op[2]
        else:
            pc = op[3]
        x,y = v
        t += 1


def check_macros():
    swap = "ca"
    left = swap+"c"
    programs = {"noop": swap*2, "first+": "a", "first-": left,
                "second+": swap+"a"+swap, "second-": swap+left+swap}
    for seq,(dx,dy) in zip(programs.values(), ((0,0),(1,0),(-1,0),(0,1),(0,-1))):
        for x,y in product(range(-3,4), repeat=2):
            a,b = x,y
            for action in seq:
                a,b = (a+1,b) if action=="a" else (b-1,a)
            assert (a,b) == (x+dx,y+dy)
    return programs


def compute():
    result = dict(raw_checks=check_arithmetic(), macros=check_macros(), samples={})
    for name,program in PROGRAMS.items():
        peak = source_peak(program)
        rows = [graph_summary(program,L) for L in range(1,6)]
        for row in rows:
            ok = peak is not None and peak < (1<<row["L"])
            assert ok == row["clean"] == bool(row["cycles"]) == bool(row["nonterminating"])
            assert len(row["cycles"]) == int(ok)
        result["samples"][name] = dict(peak=peak, controls=len(compile_program(program)[1]), widths=rows)
    return result


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    data = compute()
    assert data == json.loads(Path(__file__).with_name("results.json").read_text(encoding="utf-8"))
    total = sum(x["configurations"] for y in data["samples"].values() for x in y["widths"])
    print(f"Verified {total} configurations, {data['raw_checks']} binary steps and five two-generator macros.")
