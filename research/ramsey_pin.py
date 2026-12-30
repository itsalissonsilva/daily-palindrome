"""Optional all-width prefix check using the project's local z3-solver."""
from pathlib import Path
import sys

from .alternating_center import Exterior

PIN = ((5, 0), (6, 11), (8, 17), (13, 14))


def solver_api():
    try:
        import z3
    except ImportError:
        sys.path.insert(0, str(Path(__file__).resolve().parents[1]/".tmp"/"lyc48solver"))
        import z3
    return z3


def check_pin(depth=3, before=10, after=12, positive=False, observe=None,
              periodic=False, fourth=()):
    """Free interior carry at every addition. A larger depth uses known exteriors."""
    z = solver_api()
    if observe is None:
        observe = depth
    if not 3 <= observe <= min(depth, 11) or before < 0 or after < 1:
        raise ValueError("invalid observation window")
    solve = z.SolverFor("QF_BV")
    solve.set(timeout=20000)
    step = 0

    def box(key, maximum):
        # All expressions lie in [-10, 19] before the digit constraints,
        # and the output sum of two constrained digits lies in [0, 18].
        a = z.BitVec(key, 6)
        solve.add(a >= 0, a <= maximum)
        return a

    def advance(p, grow):
        nonlocal step
        key = str(step)+"_"
        step += 1
        f = [0]+[box(key+"f"+str(i), 1) for i in range(depth)]
        r = [int(grow)]+[box(key+"r"+str(i), 1) for i in range(depth)]
        low, high = [], []
        for i, a in enumerate(p):
            low.append(a+f[i]-10*f[i+1])
            high.append(a+r[i+1]-10*r[i])
            solve.add(low[-1] >= 0, low[-1] <= 9, high[-1] >= 0, high[-1] <= 9)
        aligned = [1]+high[:-1] if grow else high
        out = [box(key+"p"+str(i), 18) for i in range(depth)]
        solve.add(*(a == b+c for a,b,c in zip(out, low, aligned)))
        return out

    p = [17]+[box("initial"+str(i), 18) for i in range(1, depth)]
    trace = [p]
    for _ in range(before+after):
        s = advance(p, True)
        solve.add(s[0] == 8, s[1] >= 10)
        p = advance(s, False)
        solve.add(p[0] == 17)
        trace.append(p)
    window = [p[:observe] for p in trace[before:before+2]]
    if observe == 3:
        allowed = [[(17,)+PIN[i], (17,)+PIN[(i+1)%4]] for i in range(4)]
    else:
        allowed = [[e.A[i][:observe], e.A[(i+2)%8][:observe]]
                   for e in map(Exterior, range(3)) for i in range(0, 8, 2)]
    is_allowed = z.Or(*(z.And(*(a == b for p, c in zip(window, pair)
                                for a,b in zip(p,c))) for pair in allowed))
    solve.add(is_allowed if positive else z.Not(is_allowed))
    if periodic:
        solve.add(*(a == b for a,b in zip(trace[0], trace[-1])))
        solve.add(trace[0][1] == 5)
    if fourth:
        if len(fourth) > len(trace) or depth < 4:
            raise ValueError("fourth-column trace does not fit")
        for j, value in enumerate(fourth):
            solve.add(trace[j][1] == PIN[j%4][0],
                      trace[j][2] == PIN[j%4][1], trace[j][3] == value)
    result = solve.check()
    if result == z.unknown:
        return "unknown", solve.reason_unknown()
    if result == z.unsat:
        return "unsat", None
    model = solve.model()
    return "sat", [[a if isinstance(a,int) else model.eval(a).as_long()
                    for a in row] for row in trace]


if __name__ == "__main__":
    print("Positive control", check_pin(positive=True), flush=True)
    print("Departure from three positions", check_pin(), flush=True)
    print("Comparison to known fourth positions", check_pin(4), flush=True)
    print("Projected loop", check_pin(4, 0, 4, periodic=True,
                                       fourth=(7,14,14,8,7)))
    print("One more position", check_pin(5, 0, 2, observe=4,
                                         fourth=(7,14,14)))
