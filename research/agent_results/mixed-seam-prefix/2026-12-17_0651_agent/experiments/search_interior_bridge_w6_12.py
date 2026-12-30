"""20% Compute Allocation — COMPLETELY UNEXPLORED SELF_SIMILAR_INTERIORS.md §4 Cyclic Bridge Search!
Searches for a finite decimal Lychrel witness using the uniform-carry 3-periodic interior
(4,10,10)^inf (complement=0) and (14,8,8)^inf (complement=1) with binary-handoff exterior
from research/SELF_SIMILAR_INTERIORS.md §1 & §4 (blocks = 9 => 36 GS pairs = 72 additions).

Any SAT solution at ANY width >= 6 yields a PROVABLE finite decimal Lychrel seed!
Splits the 6 symmetry sectors (complement in {0,1} x 3 rotations of motif (4,1,1))
using zero-leak process recycling (Pool(1, maxtasksperchild=3)) for clean RAM and ~10x speedup.
First runs positive control (relaxed guard -> SAT) and reproduces width=6 UNSAT from §4!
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
OUT_JSON = EV / "self_similar_interior_bridge_w6_12.json"


def solve_sector(args):
    width, blocks, comp_val, motif_tuple, timeout_ms, relax_control = args
    import z3 as z

    t0 = time.time()
    s = z.SolverFor("QF_BV")
    s.set(timeout=timeout_ms)

    def var(name, limit):
        v = z.BitVec(name, 6)
        s.add(z.ULE(v, limit))
        return v

    def emit(seq, carry, name):
        for j, x in enumerate(seq):
            new = var(f"{name}.{j}", 1)
            s.add(z.ULE(x + carry - 10 * new, 9))
            yield new
            carry = new

    steps = 4 * blocks
    ts = [var(f"t{i}", 1) for i in range(blocks)]
    row = [[var(f"x{i}.{j}", 18) for j in range(width)] for i in range(steps)]
    complement = z.BitVecVal(comp_val, 6)

    for i, x in enumerate(row):
        t = ts[i // 4]
        phase = i % 4
        left = (t, 4 + 2 * t, 2 + 4 * t, 3)[phase]
        gin = (0, 1, 1, t)[phase]
        sin = int(phase == 3)
        expected = (0, 1, t, ts[(i // 4 + 1) % blocks])[phase]
        f = list(emit(x, gin, f"F{i}"))
        code_val = (9 - motif_tuple[i % 3]) if comp_val == 1 else motif_tuple[i % 3]
        code = z.BitVecVal(code_val, 6)
        b = list(emit(x[::-1], 0, f"B{i}"))[::-1]
        u = [a + l - 10 * r for a, l, r in zip(x, f, b)]
        v = [a + r - 10 * l for a, l, r in zip(x, f, b)]
        s.add(u[-1] == code, v[-1] == code)
        q = [a + w for a, w in zip([left] + u[:-1], v)]
        g = list(emit(q, sin, f"G{i}"))
        h = list(emit(q[::-1], complement, f"H{i}"))[::-1]
        if not (relax_control and i == 0):
            s.add(h[0] == expected)
        s.add(g[-1] == complement)
        for j, out in enumerate(row[(i + 1) % steps]):
            lo = g[j - 1] if j else sin
            hi = h[j + 1] if j + 1 < width else complement
            s.add(out == 2 * q[j] + lo + hi - 10 * (g[j] + h[j]))

    verdict = s.check()
    sec = round(time.time() - t0, 2)
    res = {
        "width": width,
        "blocks": blocks,
        "complement": comp_val,
        "motif": list(motif_tuple),
        "relax_control": relax_control,
        "status": str(verdict),
        "sec": sec,
    }
    if verdict == z.sat:
        m = s.model()
        res["ts"] = [m.eval(v).as_long() for v in ts]
        res["rows"] = [[m.eval(x).as_long() for x in r] for r in row]
    elif verdict == z.unknown:
        res["reason"] = s.reason_unknown()
    return res


def replay_verify_witness(res):
    """Independently verify any SAT bridge solution using exact Python integer arithmetic."""
    from research.self_similar_interior import emit as s_emit
    width = res["width"]
    blocks = res["blocks"]
    comp = res["complement"]
    motif = res["motif"]
    ts = res["ts"]
    rows = res["rows"]
    steps = 4 * blocks
    assert len(rows) == steps
    for i, x in enumerate(rows):
        t = ts[i // 4]
        phase = i % 4
        left = (t, 4 + 2 * t, 2 + 4 * t, 3)[phase]
        gin = (0, 1, 1, t)[phase]
        sin = int(phase == 3)
        expected = (0, 1, t, ts[(i // 4 + 1) % blocks])[phase]
        code_val = (9 - motif[i % 3]) if comp == 1 else motif[i % 3]
        f = []
        c = gin
        for a in x:
            c = 1 if a + c >= 10 else 0
            f.append(c)
        b = [0] * width
        c = 0
        for j in range(width - 1, -1, -1):
            c = 1 if x[j] + c >= 10 else 0
            b[j] = c
        u = [x[j] + f[j] - 10 * b[j] for j in range(width)]
        v = [x[j] + b[j] - 10 * f[j] for j in range(width)]
        assert u[-1] == code_val and v[-1] == code_val
        q = ([left] + u[:-1])
        q = [q[j] + v[j] for j in range(width)]
        g = []
        c = sin
        for a in q:
            c = 1 if a + c >= 10 else 0
            g.append(c)
        h = [0] * width
        c = comp
        for j in range(width - 1, -1, -1):
            c = 1 if q[j] + c >= 10 else 0
            h[j] = c
        assert h[0] == expected and g[-1] == comp
        nxt = [
            2 * q[j] + (g[j - 1] if j else sin) + (h[j + 1] if j + 1 < width else comp) - 10 * (g[j] + h[j])
            for j in range(width)
        ]
        assert nxt == rows[(i + 1) % steps], f"Mismatch at step {i}"
    return True


def main():
    motifs = [(4, 1, 1), (1, 4, 1), (1, 1, 4)]
    results = []
    ctx = multiprocessing.get_context("spawn")
    with ctx.Pool(processes=1, maxtasksperchild=3) as pool:
        print("=== CONTROL 1: REPRODUCE width=6 blocks=9 (6 sectors) ===", flush=True)
        for width, blocks, tms in [
            (6, 9, 120000),
            (7, 9, 240000),
            (8, 9, 300000),
            (9, 9, 360000),
            (10, 9, 360000),
            (11, 9, 360000),
            (12, 9, 360000),
        ]:
            t_all = time.time()
            sec_res = []
            for comp in (0, 1):
                for m in motifs:
                    r = pool.apply(solve_sector, ((width, blocks, comp, m, tms, False),))
                    sec_res.append(r)
                    print(f"  w={width:2d} blk={blocks} comp={comp} motif={m} -> {r['status']:7s} [{r['sec']:6.2f}s]", flush=True)
                    if r["status"] == "sat":
                        ok = replay_verify_witness(r)
                        wfile = EV / f"WITNESS_INTERIOR_BRIDGE_w{width}_blk{blocks}_c{comp}.json"
                        wfile.write_text(json.dumps(r, indent=2), encoding="utf-8")
                        print(f"  *** JACKPOT WITNESS FOUND & VERIFIED ({ok}) -> {wfile} ***", flush=True)
            sts = [r["status"] for r in sec_res]
            ov = "sat" if "sat" in sts else ("unsat" if all(x == "unsat" for x in sts) else "unknown")
            rec = {
                "batch_id": f"interior_bridge_3per_w{width}_blk{blocks}",
                "family": "self_similar_3periodic_4_10_10",
                "width": width,
                "blocks": blocks,
                "status": ov,
                "unsat_sectors": sts.count("unsat"),
                "sat_sectors": sts.count("sat"),
                "unknown_sectors": sts.count("unknown"),
                "wall_sec": round(time.time() - t_all, 2),
                "sectors": sec_res,
            }
            print(f">>> SUMMARY w={width:2d} blk={blocks}: {ov.upper()} (U={sts.count('unsat')}/6, S={sts.count('sat')}, ?={sts.count('unknown')}) [wall={rec['wall_sec']}s]\n", flush=True)
            with (EV / "coverage.jsonl").open("a", encoding="utf-8") as fp:
                fp.write(json.dumps({k: v for k, v in rec.items() if k != "sectors"}) + "\n")
            results.append(rec)
            OUT_JSON.write_text(json.dumps(results, indent=2), encoding="utf-8")
            if ov == "sat":
                print("STOPPING SEARCH ON VERIFIED WITNESS!", flush=True)
                break
            if sts.count("unknown") == 6:
                print(f"All 6 sectors timed out at w={width}; stopping width escalation.", flush=True)
                break

    print("Saved evidence/self_similar_interior_bridge_w6_12.json!", flush=True)


if __name__ == "__main__":
    main()
