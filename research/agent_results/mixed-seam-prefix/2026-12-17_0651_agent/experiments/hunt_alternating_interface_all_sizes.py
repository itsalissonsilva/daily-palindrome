"""20% Compute Allocation — All-Sizes (size = 1..∞) Moving-Interface Theorem Attempt
for DECIMAL_CONSTRUCTION.md §4/§6 Exterior(0), Exterior(1), Exterior(2)!

Combines with evidence/alternating_center_system_hunt.json (which proved size = 1..17 UNSAT
for Ext(0), Ext(1) and size = 1..16 UNSAT for Ext(2) on BOTH parities phase = 0, 1!):
  - If research.alternating_center.interface(Exterior(i), depth, phase) returns UNSAT
    for ANY depth <= 16 on BOTH phase = 0 and phase = 1, then NO single-period (repeat=1)
    translating center of ANY finite size (size = 1, 2, ..., ∞!) can exist for Exterior(i)!
  - Conversely, if SAT at large depth (e.g., depth = 8..14), we immediately inspect the
    model to see if it closes into a real symmetric finite center witness!

Also tests an independent positive control (removing the discrepancy clause MUST return SAT
reproducing the exact periodic exterior!). Uses zero-leak spawn Pool(1, maxtasksperchild=2).
"""
import json
import multiprocessing
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT / ".tmp" / "lyc48solver"))
sys.path.insert(0, str(ROOT))

RUN = Path(__file__).resolve().parent.parent
EV = RUN / "evidence"
OUT_JSON = EV / "alternating_interface_all_sizes.json"


def run_interface_worker(args):
    ext_idx, depth, phase, timeout_ms, require_discrepancy = args
    import z3
    from research.alternating_center import Exterior, interface

    t0 = time.time()
    ext = Exterior(ext_idx)
    if require_discrepancy:
        s, x = interface(ext, depth, phase=phase)
    else:
        # Positive control: identical system WITHOUT discrepancy clause (must be SAT!)
        s = z3.SolverFor("QF_BV")
        T = ext.times
        def number(name, top):
            v = z3.BitVec(name, 6)
            s.add(z3.ULE(v, top))
            return v
        def bit(name):
            return z3.If(z3.Bool(name), z3.BitVecVal(1, 6), z3.BitVecVal(0, 6))
        def start(t):
            return phase + (t + 1) // 4
        x = [[number(f"a{t}_{i}", 18) for i in range(depth)] for t in range(T)]
        def p(t, i):
            return x[t % T][i] if i >= 0 else ext.cell(t, start(t) + i)[0]
        for t in range(T):
            g = int(t % 2 == 0)
            delta = start(t + 1) - start(t)
            pad = 2
            while ext.cell(t, start(t) - pad)[0] == 9:
                pad += 1
            low = ext.cell(t, start(t) - pad)[1]
            back = ext.cell(t, start(t) - pad)[2]
            prev = None
            for i in range(-pad, depth):
                f = bit(f"f{t}_{i}")
                b = bit(f"b{t}_{i}")
                lo = number(f"l{t}_{i}", 9)
                hi = number(f"h{t}_{i}", 9)
                s.add(p(t, i) + low == lo + 10 * f, p(t, i) + b == hi + 10 * back)
                if i >= g - pad:
                    s.add(p(t + 1, i - delta) == lo + (prev if g else hi))
                low, back, prev = f, b, hi

    s.set(timeout=timeout_ms)
    ver = s.check()
    sec = round(time.time() - t0, 2)
    out = {
        "ext_idx": ext_idx,
        "depth": depth,
        "phase": phase,
        "require_discrepancy": require_discrepancy,
        "status": str(ver),
        "sec": sec,
    }
    if ver == z3.sat:
        m = s.model()
        # Record t=0 row and number of discrepant time steps at i=0
        row0 = [m.eval(x[0][i]).as_long() for i in range(depth)]
        discrep = sum(
            1 for t in range(ext.times)
            if m.eval(x[t][0]).as_long() != ext.cell(t, phase + (t + 1) // 4)[0]
        )
        out["row0"] = row0
        out["discrep_steps"] = discrep
    return out


def main():
    ctx = multiprocessing.get_context("spawn")
    report = {"controls": [], "results": []}

    with ctx.Pool(processes=1, maxtasksperchild=2) as pool:
        # Positive controls: without discrepancy clause, Ext(0) depth=4 MUST be SAT!
        ctrl = pool.apply(run_interface_worker, ((0, 4, 0, 30000, False),))
        report["controls"].append(ctrl)
        print(f"POSITIVE CONTROL Ext(0) depth=4 no-discrep -> {ctrl['status']} discrep={ctrl.get('discrep_steps')} [{ctrl['sec']}s]", flush=True)
        assert ctrl["status"] == "sat"

        # Sweep Ext(0), Ext(1), Ext(2) on BOTH phases (0, 1) across depths 1..14!
        for ext_idx in (0, 1, 2):
            to_ms = 180000 if ext_idx in (0, 1) else 240000
            for phase in (0, 1):
                print(f"\n=== MOVING INTERFACE: Exterior({ext_idx}) phase={phase} (timeout={to_ms//1000}s) ===", flush=True)
                consec_unk = 0
                for depth in (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14):
                    res = pool.apply(run_interface_worker, ((ext_idx, depth, phase, to_ms, True),))
                    report["results"].append(res)
                    extra = f" row0={res.get('row0')} discrep={res.get('discrep_steps')}" if res["status"] == "sat" else ""
                    print(f"  Ext({ext_idx}) ph={phase} depth={depth:2d} -> {res['status']:7s} [{res['sec']:6.2f}s]{extra}", flush=True)
                    OUT_JSON.write_text(json.dumps(report, indent=2), encoding="utf-8")
                    if res["status"] == "unsat":
                        print(f"  *** PROVED ALL-SIZES UNSAT FOR Exterior({ext_idx}) phase={phase} AT depth={depth}!! ***", flush=True)
                        break
                    if res["status"] == "unknown":
                        consec_unk += 1
                        if consec_unk >= 2:
                            print(f"  2 consecutive timeouts on Ext({ext_idx}) ph={phase}; advancing.", flush=True)
                            break
                    else:
                        consec_unk = 0

    OUT_JSON.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(f"\nDONE! Saved {OUT_JSON}", flush=True)


if __name__ == "__main__":
    main()
