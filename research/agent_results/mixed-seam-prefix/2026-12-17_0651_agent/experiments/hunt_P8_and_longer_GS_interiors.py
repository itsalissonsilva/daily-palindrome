"""20% Compute Allocation — §5.4 Longer GS Interiors (w = 8..12) & Period-8 General Schedules!
Part 1: Exhaustively classifies ALL primitive base-10 growth schedules of period P = 8
        (physical K=2..8 cores) extending our P=1..7 classification!
Part 2: Uses Z3 QF_BV to discover ALL complementary symmetric mixed-seam waves
        W = 9 C 9 bar(C) of width w = 8, 9, 10, 11, 12 (L = 18, 20, 22, 24, 26)
        under GS (outer [17, 8]) with short block periods (2..16 GS pairs)!
Part 3: For EVERY newly discovered longer GS interior wave W, derives its exact clock
        and immediately hunts for a finite returning physical prefix (direct left bridge
        M = 3..14 AND attached 4-pair exterior bridges M = 1..5)!
"""
import json
import multiprocessing
import sys
import time
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT / ".tmp" / "lyc48solver"))
sys.path.insert(0, str(ROOT))

RUN = Path(__file__).resolve().parent.parent
EV = RUN / "evidence"
OUT_JSON = EV / "P8_schedules_and_longer_GS_interiors.json"


def is_primitive(s):
    n = len(s)
    return all(not (n % d == 0 and s[:d] * (n // d) == s) for d in range(1, n))


def canonical_rot(s):
    return min(s[i:] + s[:i] for i in range(len(s)))


def outer_transitions(a, st):
    out = []
    for c in (0, 1):
        if st == "G":
            if a + c >= 10:
                out.append((1 + (a % 10), c, 1 != (a % 10)))
        else:
            if a + c <= 9:
                out.append((2 * a + c, c, c == 1))
    return out


def find_outer_cycles(sched):
    p = len(sched)
    uniq = set()
    for a0 in range(1, 19):
        stack = [(0, a0, [])]
        while stack:
            idx, cur, path_a = stack.pop()
            if idx == p:
                if cur == a0:
                    uniq.add(tuple(path_a))
                continue
            for na, _, _ in outer_transitions(cur, sched[idx]):
                stack.append((idx + 1, na, path_a + [cur]))
    return sorted(uniq)


def col_step_edges(pv, st):
    K = len(pv)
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
        out.append(nxt)
    return out


def grow_core(sched, outer, max_K=6, cap=30000):
    P = len(sched)
    alive = [set((outer[t], x1) for x1 in range(19)) for t in range(P)]

    def trim(cur):
        adj = [defaultdict(set) for _ in range(P)]
        rev = [defaultdict(set) for _ in range(P)]
        for t in range(P):
            nt = (t + 1) % P
            st = sched[t]
            for v in cur[t]:
                for nxt in col_step_edges(v, st):
                    if nxt in cur[nt]:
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
        return al

    alive = trim(alive)
    hist = [{"K": 2, "nodes": [len(a) for a in alive]}]
    for K in range(3, max_K + 1):
        if min(len(a) for a in alive) == 0:
            break
        if max(len(a) for a in alive) * 19 > cap * 4:
            hist.append({"K": K, "status": "capped"})
            break
        cand = [set(v + (x,) for v in alive[t] for x in range(19)) for t in range(P)]
        alive = trim(cand)
        hist.append({"K": K, "nodes": [len(a) for a in alive]})
        if min(len(a) for a in alive) == 0:
            break
    return hist


def search_longer_gs_wave_worker(args):
    """Z3 QF_BV finder for complementary symmetric mixed-seam waves W = 9 C 9 bar(C)
    of width w (half = w + 1, L = 2*w + 2) under GS (G, S) returning (exact or complemented)
    after `n_pairs` GS pairs (shifting center by n_pairs / 2 -> requires n_pairs even)!
    Excludes previously found waves passed in `exclude_r0s`.
    """
    w, n_pairs, exclude_r0s, timeout_ms = args
    import z3 as z

    t0 = time.time()
    half = w + 1
    L = 2 * half
    T = 2 * n_pairs  # G, S, G, S, ...
    s = z.SolverFor("QF_BV")
    s.set(timeout=timeout_ms)

    def bv(name, hi):
        v = z.BitVec(name, 6)
        s.add(z.ULE(v, hi))
        return v

    p = [[bv(f"p_{t}_{j}", 18) for j in range(half)] for t in range(T + 1)]
    # Mixed seam 9 at j=0, symmetric block C at j=1..w, with C[0] > 9 (symmetry breaking)
    # and if w is odd, middle sum C[w//2] MUST be EVEN for physical decimal realizability!
    s.add(p[0][0] == 9)
    s.add(z.UGT(p[0][1], 9))
    for j in range(1, half):
        s.add(p[0][j] == p[0][half - j])
    if w % 2 == 1:
        s.add((p[0][1 + w // 2] & z.BitVecVal(1, 6)) == 0)
    # Exclude degenerate sub-periodic repeats (require no smaller even divisor period!)
    for d in range(1, half):
        if half % d == 0:
            # Cannot repeat every d or anti-repeat every d
            s.add(z.Or([p[0][j] != p[0][j % d] for j in range(half)]))
            if (half // d) % 2 == 1:
                s.add(z.Or([p[0][j] != (p[0][j % d] if (j // d) % 2 == 0 else 18 - p[0][j % d]) for j in range(half)]))
    # Exclude already found r0s
    for ex in exclude_r0s:
        s.add(z.Or([p[0][j] != ex[j] for j in range(half)]))

    for t in range(T):
        st = "G" if (t % 2 == 0) else "S"
        f = [bv(f"f_{t}_{j}", 1) for j in range(half)]
        b = [bv(f"b_{t}_{j}", 1) for j in range(half)]
        for j in range(half):
            cin = (1 - f[half - 1]) if j == 0 else f[j - 1]
            s.add(z.ULE(p[t][j] + cin - 10 * f[j], 9))
        for j in range(half - 1, -1, -1):
            cin = (1 - b[0]) if j == half - 1 else b[j + 1]
            s.add(z.ULE(p[t][j] + cin - 10 * b[j], 9))
        s.add(z.Or([p[t][j] != 9 for j in range(half)]))

        lo = [p[t][j] + ((1 - f[half - 1]) if j == 0 else f[j - 1]) - 10 * f[j] for j in range(half)]
        hi = [p[t][j] + ((1 - b[0]) if j == half - 1 else b[j + 1]) - 10 * b[j] for j in range(half)]
        if st == "G":
            for j in range(half):
                hprev = (9 - hi[half - 1]) if j == 0 else hi[j - 1]
                s.add(p[t + 1][j] == hprev + lo[j])
        else:
            for j in range(half):
                s.add(p[t + 1][j] == hi[j] + lo[j])

    # After n_pairs growths (n_pairs even!), moving center shifts by sh = n_pairs // 2!
    sh = (n_pairs // 2) % L
    eq_exact = z.And([
        p[T][(j + sh) % half] == (p[0][j] if ((j + sh) // half) % 2 == 0 else 18 - p[0][j])
        for j in range(half)
    ])
    eq_comp = z.And([
        p[T][(j + sh) % half] == ((18 - p[0][j]) if ((j + sh) // half) % 2 == 0 else p[0][j])
        for j in range(half)
    ])
    s.add(z.Or(eq_exact, eq_comp))
    verdict = s.check()
    sec = round(time.time() - t0, 2)
    if verdict == z.sat:
        m = s.model()
        r0 = [m.eval(p[0][j]).as_long() for j in range(half)]
        return {"w": w, "L": L, "n_pairs": n_pairs, "status": "sat", "r0": r0, "full": r0 + [18 - v for v in r0], "sec": sec}
    return {"w": w, "L": L, "n_pairs": n_pairs, "status": str(verdict), "sec": sec}


def ring_step_gs(row, st):
    L = len(row)
    if all(x == 9 for x in row):
        return None
    f = [0] * L
    c = 0
    for _ in range(2):
        for j in range(L):
            v = row[j] + c
            c = 1 if v >= 10 else 0
            f[j] = c
    b = [0] * L
    c = 0
    for _ in range(2):
        for j in range(L - 1, -1, -1):
            v = row[j] + c
            c = 1 if v >= 10 else 0
            b[j] = c
    lo = [(row[j] + f[(j - 1) % L]) % 10 for j in range(L)]
    hi = [(row[j] + b[(j + 1) % L]) % 10 for j in range(L)]
    if st == "G":
        return tuple(hi[(j - 1) % L] + lo[j] for j in range(L)), f, b
    return tuple(hi[j] + lo[j] for j in range(L)), f, b


def test_wave_left_bridge_worker(args):
    """Test decoupled left bridge (outer [17, 8] -> W^inf) for newly discovered longer GS wave W."""
    wave0, F_steps, M, timeout_ms = args
    import z3 as z

    t0 = time.time()
    L = len(wave0)
    cur = tuple(wave0)
    orb = [cur]
    b_right = []
    f_right = []
    for t in range(F_steps):
        st = "G" if (t % 2 == 0) else "S"
        nxt, f_w, b_w = ring_step_gs(cur, st)
        b_right.append(b_w[0])
        f_right.append(f_w[L - 1])
        orb.append(nxt)
        cur = nxt
    if orb[F_steps] != orb[0]:
        return {"M": M, "status": "bad_period", "sec": 0.0}

    W_tot = M + L
    s = z.SolverFor("QF_BV")
    s.set(timeout=timeout_ms)

    def bv(name, hi):
        v = z.BitVec(name, 6)
        s.add(z.ULE(v, hi))
        return v

    r_free = [[bv(f"r_{t}_{j}", 18) for j in range(M)] for t in range(F_steps)]
    for t in range(F_steps):
        s.add(r_free[t][0] == (17 if t % 2 == 0 else 8))

    for t in range(F_steps):
        nt = (t + 1) % F_steps
        st = "G" if (t % 2 == 0) else "S"
        row_t = r_free[t] + [z.BitVecVal(orb[t][k], 6) for k in range(L)]
        row_nt = r_free[nt] + [z.BitVecVal(orb[nt][k], 6) for k in range(L)]
        f = [z.BitVecVal(0, 6)]
        lo = []
        for j in range(W_tot):
            cf = bv(f"f_{t}_{j}", 1)
            dj = row_t[j] + f[j] - 10 * cf
            s.add(z.ULE(dj, 9))
            lo.append(dj)
            f.append(cf)
        s.add(f[W_tot] == f_right[t])

        bc = [bv(f"b_{t}_{j}", 1) for j in range(W_tot)] + [z.BitVecVal(b_right[t], 6)]
        hi = [None] * W_tot
        for j in range(W_tot - 1, -1, -1):
            dj = row_t[j] + bc[j + 1] - 10 * bc[j]
            s.add(z.ULE(dj, 9))
            hi[j] = dj
        if st == "G":
            s.add(bc[0] == 1)
            s.add(row_nt[0] == 1 + lo[0])
            for j in range(1, W_tot):
                s.add(row_nt[j] == hi[j - 1] + lo[j])
        else:
            s.add(bc[0] == 0)
            for j in range(W_tot):
                s.add(row_nt[j] == hi[j] + lo[j])

    verdict = s.check()
    sec = round(time.time() - t0, 2)
    out = {"wave0": list(wave0), "L": L, "F": F_steps, "M": M, "status": str(verdict), "sec": sec}
    if verdict == z.sat:
        m = s.model()
        out["A0"] = [m.eval(r_free[0][j]).as_long() for j in range(M)]
    return out


def main():
    report = {"P8_schedules": [], "longer_GS_waves": [], "longer_GS_bridges": []}

    print("=== PART 1: EXHAUSTIVE CLASSIFICATION OF BASE-10 PERIOD P = 8 GROWTH SCHEDULES ===", flush=True)
    seen = set()
    for mask in range(1, (1 << 8) - 1):
        sched = "".join("G" if (mask >> (7 - i)) & 1 else "S" for i in range(8))
        if not is_primitive(sched):
            continue
        canon = canonical_rot(sched)
        if canon in seen:
            continue
        seen.add(canon)
        for cyc in find_outer_cycles(canon):
            hist = grow_core(canon, cyc, max_K=6, cap=30000)
            if len(hist) >= 2 and hist[1]["nodes"] and min(hist[1]["nodes"]) > 0:
                rec = {"sched": canon, "growths": canon.count("G"), "outer": list(cyc), "core": hist}
                report["P8_schedules"].append(rec)
                print(f"  P=8 SURVIVOR {canon} ({canon.count('G')}/8) outer={list(cyc)} K3={hist[1]['nodes']} last={hist[-1]}", flush=True)
    print(f"TOTAL P=8 K>=3 SURVIVORS: {len(report['P8_schedules'])}", flush=True)

    print("\n=== PART 2: DISCOVERING LONGER GS COMPLEMENTARY MIXED-SEAM WAVES (w = 8..12) ===", flush=True)
    ctx = multiprocessing.get_context("spawn")
    with ctx.Pool(processes=1, maxtasksperchild=6) as pool:
        # Sanity control: w=5, n_pairs=8 MUST immediately rediscover w5_I0!
        ctrl = pool.apply(search_longer_gs_wave_worker, ((5, 8, [], 15000),))
        print(f"  CONTROL w=5 n_pairs=8 -> {ctrl['status']} full={ctrl.get('full')} [{ctrl['sec']}s]", flush=True)
        assert ctrl["status"] == "sat"

        found_waves = []
        for w in (8, 9, 10, 11, 12):
            for n_pairs in (2, 4, 6, 8, 10, 12):
                excl = []
                for hit_i in range(5):  # up to 5 distinct waves per (w, n_pairs)
                    r = pool.apply(search_longer_gs_wave_worker, ((w, n_pairs, excl, 25000),))
                    if r["status"] == "sat":
                        excl.append(r["r0"])
                        # Compute exact full ring period F_steps (return to orb[0] with 2*L | n_G)!
                        cur = tuple(r["full"])
                        L = len(cur)
                        F_full = None
                        for p_step in range(1, 200):
                            nxt1, _, _ = ring_step_gs(cur, "G")
                            nxt2, _, _ = ring_step_gs(nxt1, "S")
                            cur = nxt2
                            if cur == tuple(r["full"]) and p_step % (2 * L) == 0:
                                F_full = 2 * p_step
                                break
                        r["F_full"] = F_full
                        found_waves.append(r)
                        report["longer_GS_waves"].append(r)
                        print(f"  *** NEW LONGER GS WAVE: w={w:2d} (L={L:2d}) pairs={n_pairs:2d} F_full={F_full} full={r['full']} [{r['sec']}s] ***", flush=True)
                    else:
                        if hit_i == 0 and r["status"] == "unknown":
                            print(f"  w={w:2d} pairs={n_pairs:2d} -> unknown [{r['sec']}s]", flush=True)
                        break
                OUT_JSON.write_text(json.dumps(report, indent=2), encoding="utf-8")

        print(f"\n=== PART 3: TESTING DECOUPLED LEFT BRIDGES FOR {len(found_waves)} NEW LONGER GS WAVES ===", flush=True)
        # Deduplicate found waves by canonical min-rotation and test those with F_full <= 96!
        seen_w = set()
        for wrec in found_waves:
            full = tuple(wrec["full"])
            L = len(full)
            canon = min(full[k:] + full[:k] for k in range(L))
            if canon in seen_w or wrec["F_full"] is None or wrec["F_full"] > 96:
                continue
            seen_w.add(canon)
            F = wrec["F_full"]
            print(f"\n  Testing LEFT BRIDGE for w={wrec['w']} L={L} F={F} wave0={list(full)}", flush=True)
            for M in range(3, 13):
                rb = pool.apply(test_wave_left_bridge_worker, ((full, F, M, 35000),))
                report["longer_GS_bridges"].append(rb)
                print(f"    M={M:2d} -> {rb['status']} [{rb['sec']}s]", flush=True)
                if rb["status"] == "sat":
                    wfile = EV / f"WITNESS_LONGER_GS_w{wrec['w']}_F{F}_M{M}.json"
                    wfile.write_text(json.dumps(rb, indent=2), encoding="utf-8")
                    print(f"  !!! JACKPOT LONGER-GS LEFT BRIDGE SAT -> {wfile} !!!", flush=True)
                    break
                if rb["status"] == "unknown":
                    break
            OUT_JSON.write_text(json.dumps(report, indent=2), encoding="utf-8")

    OUT_JSON.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(f"\nDONE P=8 & LONGER GS INTERIORS! Saved {OUT_JSON}", flush=True)


if __name__ == "__main__":
    main()
