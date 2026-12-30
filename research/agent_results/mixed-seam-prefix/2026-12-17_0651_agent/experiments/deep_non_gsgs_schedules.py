"""20% Compute Allocation — Deep Exploration of Non-GSGS Base-10 Growth Schedules!
Tests the 4 brand-new P<=7 surviving physical 3-column schedules discovered in
general_growth_schedules_P1_7.json:
  1. GSSS    (1/4, outer=[10, 1, 2, 5])
  2. GGSSS   (2/5, outer=[9, 10, 1, 2, 4])
  3. GGGSSSS (3/7, outer=[18, 9, 10, 1, 2, 4, 9])
  4. GSGSGSS (3/7, outer=[16, 7, 15, 6, 13, 4, 8])

Part 1: Grow exact K-column physical edge automaton from K=3 -> K=4, 5, 6, 7, 8
  (also checking for periodic 1-sided exterior cycles like base10_gsgsgsgs_cycles!).
Part 2: Search for 2-sided spatially periodic interior waves (period L = 1..8) under
  each surviving schedule (using exact modular / Z3 or direct ring evolution)!
"""
import json
import sys
import time
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT / ".tmp" / "lyc48solver"))
sys.path.insert(0, str(ROOT))

RUN = Path(__file__).resolve().parent.parent
EV = RUN / "evidence"


def col_step_edges(pv, st):
    """Given K-tuple pv and step type 'G' or 'S', return list of (nxt_K_tuple, carry_out_colK, r_in)."""
    K = len(pv)
    # Forward carries f[0]=0
    f = [0] * (K + 1)
    lo = [0] * K
    for j in range(K):
        v = pv[j] + f[j]
        lo[j] = v % 10
        f[j + 1] = v // 10
    out = []
    for r in (0, 1):
        b = [0] * (K + 1)
        b[K] = r
        hi = [0] * K
        for j in range(K - 1, -1, -1):
            v = pv[j] + b[j + 1]
            hi[j] = v % 10
            b[j] = v // 10
        if st == "G":
            if b[0] != 1:
                continue
            nxt = tuple([1 + lo[0]] + [hi[j - 1] + lo[j] for j in range(1, K)])
        else:
            if b[0] != 0:
                continue
            nxt = tuple(hi[j] + lo[j] for j in range(K))
        out.append((nxt, f[K], r, b[0]))
    return out


def grow_physical_core(sched, outer_cycle, max_K=7, max_nodes_cap=50000):
    """Inductively grow exact K-column bi-infinite physical core from K=2 up to max_K."""
    P = len(sched)
    # Start at K=2
    alive = [set((outer_cycle[t], x1) for x1 in range(19)) for t in range(P)]

    def trim(cur_alive):
        adj = [defaultdict(set) for _ in range(P)]
        rev = [defaultdict(set) for _ in range(P)]
        for t in range(P):
            nt = (t + 1) % P
            st = sched[t]
            for v in cur_alive[t]:
                for nxt, _, _, _ in col_step_edges(v, st):
                    if nxt in cur_alive[nt]:
                        adj[t][v].add(nxt)
                        rev[nt][nxt].add(v)
        al = [set(adj[t].keys()) & set(rev[t].keys()) for t in range(P)]
        changed = True
        while changed:
            changed = False
            for t in range(P):
                nt = (t + 1) % P
                pt = (t - 1) % P
                na = {v for v in al[t] if any(u in al[nt] for u in adj[t][v]) and any(u in al[pt] for u in rev[t][v])}
                if len(na) != len(al[t]):
                    al[t] = na
                    changed = True
        edges = [sum(1 for v in al[t] for u in adj[t][v] if u in al[(t + 1) % P]) for t in range(P)]
        return al, edges

    alive, edges = trim(alive)
    history = [{"K": 2, "nodes": [len(a) for a in alive], "edges": edges}]
    for K in range(3, max_K + 1):
        if min(len(a) for a in alive) == 0:
            break
        if max(len(a) for a in alive) * 19 > max_nodes_cap * 4:
            history.append({"K": K, "status": "skipped_cap", "prev_max_nodes": max(len(a) for a in alive)})
            break
        # Expand each alive (K-1)-tuple by appending x_{K-1} in 0..18
        cand = [set(v + (x,) for v in alive[t] for x in range(19)) for t in range(P)]
        alive, edges = trim(cand)
        history.append({"K": K, "nodes": [len(a) for a in alive], "edges": edges})
        if min(len(a) for a in alive) == 0:
            break
    return history, alive


def search_1sided_periodic_exterior(sched, outer_cycle, stem_len=6, period_L=4, time_mult=1, timeout_ms=20000):
    """Use Z3 QF_BV to check if a 1-sided formal exterior A B^inf exists for schedule `sched`
    with temporal period P * time_mult, stem length `stem_len`, spatial period `period_L`!"""
    import z3 as z
    P = len(sched)
    T = P * time_mult
    W = stem_len + period_L
    s = z.SolverFor("QF_BV")
    s.set(timeout=timeout_ms)

    def bv(name, hi):
        v = z.BitVec(name, 6)
        s.add(z.ULE(v, hi))
        return v

    p = [[bv(f"p_{t}_{j}", 18) for j in range(W)] for t in range(T)]
    for t in range(T):
        s.add(p[t][0] == outer_cycle[t % P])
        st = sched[t % P]
        # Forward carries: f[0] = 0, f[j+1] = (p[t][j] + f[j] >= 10)
        # On periodic region j = stem_len .. W-1, forward carry MUST wrap: f[W] == f[stem_len]!
        f = [z.BitVecVal(0, 6)]
        lo = []
        for j in range(W):
            cf = bv(f"f_{t}_{j}", 1)
            d = p[t][j] + f[j] - 10 * cf
            s.add(z.ULE(d, 9))
            lo.append(d)
            f.append(cf)
        s.add(f[W] == f[stem_len])

        # Reverse carries: wrap on periodic region: b[W] == b[stem_len]!
        b = [bv(f"b_{t}_{j}", 1) for j in range(W + 1)]
        s.add(b[W] == b[stem_len])
        hi = [None] * W
        for j in range(W - 1, -1, -1):
            d = p[t][j] + b[j + 1] - 10 * b[j]
            s.add(z.ULE(d, 9))
            hi[j] = d

        nt = (t + 1) % T
        if st == "G":
            s.add(b[0] == 1)
            s.add(p[nt][0] == 1 + lo[0])
            for j in range(1, W):
                s.add(p[nt][j] == hi[j - 1] + lo[j])
        else:
            s.add(b[0] == 0)
            for j in range(W):
                s.add(p[nt][j] == hi[j] + lo[j])

    res = s.check()
    if res == z.sat:
        m = s.model()
        rows = [[m.eval(p[t][j]).as_long() for j in range(W)] for t in range(T)]
        return "sat", rows
    return str(res), None


def main():
    targets = [
        ("GSSS",    (10, 1, 2, 5)),
        ("GGSSS",   (9, 10, 1, 2, 4)),
        ("GGGSSSS", (18, 9, 10, 1, 2, 4, 9)),
        ("GSGSGSS", (16, 7, 15, 6, 13, 4, 8)),
    ]
    report = {}
    print("=== PART 1: EXACT K-COLUMN PHYSICAL CORE GROWTH (K = 2..8) ===", flush=True)
    for sched, outer in targets:
        t0 = time.time()
        hist, alive = grow_physical_core(sched, outer, max_K=8, max_nodes_cap=60000)
        report[sched] = {"outer": list(outer), "core_growth": hist}
        print(f"\nSchedule {sched} outer={list(outer)} [{time.time()-t0:.2f}s]:", flush=True)
        for h in hist:
            print(f"  {h}", flush=True)
        if hist[-1].get("nodes") and min(hist[-1]["nodes"]) > 0 and max(hist[-1]["nodes"]) <= 20:
            print(f"  Sample phase-0 alive words: {sorted(alive[0])[:5]}", flush=True)

    print("\n=== PART 2: QUICK Z3 CHECK FOR SMALL 1-SIDED PERIODIC EXTERIORS ===", flush=True)
    for sched, outer in targets:
        # Only test schedules still alive at K=6!
        last_h = report[sched]["core_growth"][-1]
        if last_h.get("nodes") and min(last_h["nodes"]) == 0:
            print(f"  {sched}: DIED at K={last_h['K']} -> IMPOSSIBLE FOREVER (PROVED!)", flush=True)
            continue
        ext_hits = []
        for mult in (1, 2):
            for L in (1, 2, 3, 4, 5, 6, 8):
                st, rows = search_1sided_periodic_exterior(sched, outer, stem_len=6, period_L=L, time_mult=mult, timeout_ms=10000)
                if st == "sat":
                    print(f"  *** {sched} mult={mult} L={L} -> SAT!! row0={rows[0]} ***", flush=True)
                    ext_hits.append({"mult": mult, "L": L, "row0": rows[0], "rows": rows})
                elif st == "unknown":
                    print(f"  {sched} mult={mult} L={L} -> unknown (10s)", flush=True)
        report[sched]["periodic_exteriors"] = ext_hits
        print(f"  {sched}: found {len(ext_hits)} periodic exteriors (mult in 1..2, L in 1..8)", flush=True)

    out = EV / "deep_non_gsgs_schedules.json"
    out.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(f"\nSaved {out}", flush=True)


if __name__ == "__main__":
    main()
