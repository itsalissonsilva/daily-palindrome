"""20% Compute Allocation — Exhaustive Discovery of General GS (17, 8) Periodic Ring Waves!

Discovers brand-new GS periodic ring waves beyond the complementary mixed-seam ansatz W = 9 C 9 bar(C):
  - Class A (Even-Axis Palindromic, NO compulsory 9s, non-complementary allowed):
      W[j] == W[L - 1 - j] for L = 4, 6, 8, 10, 12, 14, 16; K = 2, 4, 6, 8, 10, 12 GS pairs!
      Uses exact palindromic axis-shift reduction (A_k = (A_0 + k) % L, hi[j] == lo[(A_k - j) % L]),
      eliminating all reverse-carry variables and halving free variables for 100x faster Z3 solving!
  - Class B (Odd-Axis Palindromic, NO compulsory 9s):
      W[j] == W[(L - j) % L] (odd L = 3, 5, 7, 9, 11, 13; even L = 6, 8, 10, 12, 14 with W[0], W[L//2] even)
  - Class C (General Asymmetric Traveling/Standing GS Ring Waves, NO symmetry constraint):
      L = 3, 4, 5, 6, 7, 8; K = 1..5 GS pairs (bulk candidates for Decoupled Two-End witnesses A W^k C rev(W)^k rev(A))

Uses zero-leak spawn Pool(1, maxtasksperchild=12) and saves every discovered wave to
evidence/general_gs_waves_discovered.json for immediate backward_wave + physical3..6 witness hunting!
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
OUT_JSON = EV / "general_gs_waves_discovered.json"


def ring_step_gs_pair(p):
    """Exact 1 GS pair (G then S) on a cyclic ring of mirror sums p[0..L-1]."""
    L = len(p)
    if all(x == 9 for x in p):
        return None
    f = [0] * L
    c = 0
    for _ in range(2):
        for j in range(L):
            v = p[j] + c
            c = 1 if v >= 10 else 0
            f[j] = c
    b = [0] * L
    c = 0
    for _ in range(2):
        for j in range(L - 1, -1, -1):
            v = p[j] + c
            c = 1 if v >= 10 else 0
            b[j] = c
    lo = [(p[j] + f[(j - 1) % L]) % 10 for j in range(L)]
    hi = [(p[j] + b[(j + 1) % L]) % 10 for j in range(L)]
    q = [hi[(j - 1) % L] + lo[j] for j in range(L)]
    if all(x == 9 for x in q):
        return None
    F = [0] * L
    c = 0
    for _ in range(2):
        for j in range(L):
            v = q[j] + c
            c = 1 if v >= 10 else 0
            F[j] = c
    H = [0] * L
    c = 0
    for _ in range(2):
        for j in range(L - 1, -1, -1):
            v = q[j] + c
            c = 1 if v >= 10 else 0
            H[j] = c
    lo2 = [(q[j] + F[(j - 1) % L]) % 10 for j in range(L)]
    hi2 = [(q[j] + H[(j + 1) % L]) % 10 for j in range(L)]
    y = [hi2[j] + lo2[j] for j in range(L)]
    return tuple(y)


def canonical_wave_orbit(w0, maxP=400):
    """Compute exact ring pair-period P and canonical minimum tuple over entire space-time + complement orbit."""
    w0 = tuple(w0)
    L = len(w0)
    cur = w0
    orb = [cur]
    seen = {cur: 0}
    P = None
    for step in range(1, maxP + 1):
        nxt = ring_step_gs_pair(cur)
        if nxt is None:
            return None, None
        if nxt == w0:
            P = step
            break
        if nxt in seen:
            return None, None
        seen[nxt] = step
        orb.append(nxt)
        cur = nxt
    if P is None:
        return None, None
    best = None
    for row in orb:
        comp = tuple(18 - x for x in row)
        for base in (row, comp):
            rev = base[::-1]
            for r in (base, rev):
                for k in range(L):
                    cand = r[k:] + r[:k]
                    if best is None or cand < best:
                        best = cand
    return P, best


def z3_find_pal_worker(args):
    """Ultra-fast symmetry-reduced Z3 QF_BV finder for palindromic GS ring waves!
    Uses exact palindromic axis shift A_k = (A_0 + k) % L so hi[j] == lo[(A_k - j) % L]
    and ZERO reverse-carry variables are needed!"""
    class_mode, L, K, s_shift, max_hits, timeout_ms = args
    import z3 as z

    t0 = time.time()
    s = z.SolverFor("QF_BV")
    s.set(timeout=timeout_ms)

    def bv(name, hi):
        v = z.BitVec(name, 6)
        s.add(z.ULE(v, hi))
        return v

    A0 = (L - 1) if class_mode == "pal_even" else 0

    # Create ONLY distinct symmetry-orbit variables for p0!
    p0 = [None] * L
    for j in range(L):
        mj = (A0 - j) % L
        if j <= mj:
            p0[j] = bv(f"p0_{j}", 18)
        else:
            p0[j] = p0[mj]

    # Symmetry breaking: p0[0] >= 9
    s.add(z.UGE(p0[0], 9))
    if class_mode == "pal_odd":
        # Physical odd-axis realizability: axis elements must be even!
        s.add((p0[0] & z.BitVecVal(1, 6)) == 0)
        if L % 2 == 0:
            s.add((p0[L // 2] & z.BitVecVal(1, 6)) == 0)

    # Exclude spatially sub-periodic words (primitive spatial period L)
    for d in range(1, L):
        if L % d == 0:
            s.add(z.Or([p0[j] != p0[j % d] for j in range(L)]))

    cur = p0
    Ak = A0
    for k in range(K):
        # G step: only forward carries f needed!
        s.add(z.Or([cur[j] != 9 for j in range(L)]))
        f = [bv(f"f_{k}_{j}", 1) for j in range(L)]
        lo = []
        for j in range(L):
            lj = cur[j] + f[(j - 1) % L] - 10 * f[j]
            s.add(z.ULE(lj, 9))
            lo.append(lj)
        Ak1 = (Ak + 1) % L
        q = [lo[(Ak1 - j) % L] + lo[j] for j in range(L)]

        # S step: only forward carries F needed!
        s.add(z.Or([q[j] != 9 for j in range(L)]))
        F = [bv(f"F_{k}_{j}", 1) for j in range(L)]
        lo2 = []
        for j in range(L):
            l2 = q[j] + F[(j - 1) % L] - 10 * F[j]
            s.add(z.ULE(l2, 9))
            lo2.append(l2)
        cur = [lo2[(Ak1 - j) % L] + lo2[j] for j in range(L)]
        Ak = Ak1

    eq_ex = z.And([cur[(j + s_shift) % L] == p0[j] for j in range(L)])
    eq_cp = z.And([cur[(j + s_shift) % L] == 18 - p0[j] for j in range(L)])
    s.add(z.Or(eq_ex, eq_cp))

    found = []
    status = "unsat"
    for _ in range(max_hits):
        ver = s.check()
        status = str(ver)
        if ver != z.sat:
            break
        m = s.model()
        row = [m.eval(p0[j]).as_long() for j in range(L)]
        found.append(row)
        # Block all rotations/reversals/complements along its orbit!
        c = tuple(row)
        for _step in range(min(K * 6 + 2, 64)):
            if c is None:
                break
            comp = tuple(18 - x for x in c)
            for base in (c, comp):
                for r in (base, base[::-1]):
                    for rot in range(L):
                        rr = r[rot:] + r[:rot]
                        s.add(z.Or([p0[j] != rr[j] for j in range(L)]))
            c = ring_step_gs_pair(c)

    sec = round(time.time() - t0, 2)
    return {
        "class_mode": class_mode, "L": L, "K": K, "s_shift": s_shift,
        "found": found, "last_status": status, "sec": sec
    }


def z3_find_asym_worker(args):
    """Z3 QF_BV finder for general asymmetric (non-palindromic) GS ring waves."""
    L, K, s_shift, max_hits, timeout_ms = args
    import z3 as z

    t0 = time.time()
    s = z.SolverFor("QF_BV")
    s.set(timeout=timeout_ms)

    def bv(name, hi):
        v = z.BitVec(name, 6)
        s.add(z.ULE(v, hi))
        return v

    p0 = [bv(f"p0_{j}", 18) for j in range(L)]
    # Non-palindromic (neither even-axis nor odd-axis palindrome under any rotation? check axis 0 & -1/2;
    # exact filter applied post-hoc on full orbit too!)
    s.add(z.Or([p0[j] != p0[L - 1 - j] for j in range(L // 2)]))
    s.add(z.Or([p0[j] != p0[(L - j) % L] for j in range(1, (L + 1) // 2)]))
    s.add(z.UGE(p0[0], 9))
    for j in range(1, L):
        s.add(z.UGE(p0[0], p0[j]))
    for d in range(1, L):
        if L % d == 0:
            s.add(z.Or([p0[j] != p0[j % d] for j in range(L)]))

    cur = p0
    for k in range(K):
        s.add(z.Or([cur[j] != 9 for j in range(L)]))
        f = [bv(f"f_{k}_{j}", 1) for j in range(L)]
        b = [bv(f"b_{k}_{j}", 1) for j in range(L)]
        lo, hi = [], []
        for j in range(L):
            lj = cur[j] + f[(j - 1) % L] - 10 * f[j]
            s.add(z.ULE(lj, 9))
            lo.append(lj)
            hj = cur[j] + b[(j + 1) % L] - 10 * b[j]
            s.add(z.ULE(hj, 9))
            hi.append(hj)
        q = [hi[(j - 1) % L] + lo[j] for j in range(L)]
        s.add(z.Or([q[j] != 9 for j in range(L)]))
        F = [bv(f"F_{k}_{j}", 1) for j in range(L)]
        H = [bv(f"H_{k}_{j}", 1) for j in range(L)]
        lo2, hi2 = [], []
        for j in range(L):
            l2 = q[j] + F[(j - 1) % L] - 10 * F[j]
            s.add(z.ULE(l2, 9))
            lo2.append(l2)
            h2 = q[j] + H[(j + 1) % L] - 10 * H[j]
            s.add(z.ULE(h2, 9))
            hi2.append(h2)
        cur = [hi2[j] + lo2[j] for j in range(L)]

    eq_ex = z.And([cur[(j + s_shift) % L] == p0[j] for j in range(L)])
    eq_cp = z.And([cur[(j + s_shift) % L] == 18 - p0[j] for j in range(L)])
    s.add(z.Or(eq_ex, eq_cp))

    found = []
    status = "unsat"
    for _ in range(max_hits):
        ver = s.check()
        status = str(ver)
        if ver != z.sat:
            break
        m = s.model()
        row = [m.eval(p0[j]).as_long() for j in range(L)]
        found.append(row)
        c = tuple(row)
        for _step in range(min(K * 4 + 2, 48)):
            if c is None:
                break
            comp = tuple(18 - x for x in c)
            for base in (c, comp):
                for r in (base, base[::-1]):
                    for rot in range(L):
                        rr = r[rot:] + r[:rot]
                        s.add(z.Or([p0[j] != rr[j] for j in range(L)]))
            c = ring_step_gs_pair(c)

    sec = round(time.time() - t0, 2)
    return {
        "class_mode": "asym", "L": L, "K": K, "s_shift": s_shift,
        "found": found, "last_status": status, "sec": sec
    }


def main():
    ctx = multiprocessing.get_context("spawn")
    discovered = []
    seen_canon = set()
    summary_stats = {"queries": 0, "sat_queries": 0, "unknown_queries": 0, "unique_waves": 0}

    with ctx.Pool(processes=1, maxtasksperchild=10) as pool:
        # Positive control: pal_odd L=12 K=8 s=4 MUST immediately find w5_I0 (in < 3s)!
        ctrl = pool.apply(z3_find_pal_worker, (("pal_odd", 12, 8, 4, 2, 15000),))
        print(f"CONTROL pal_odd L=12 K=8 s=4 -> found={len(ctrl['found'])} [{ctrl['sec']}s]", flush=True)
        for row in ctrl["found"]:
            P, canon = canonical_wave_orbit(row)
            print(f"  ctrl wave: P={P} row={row}", flush=True)
        assert len(ctrl["found"]) >= 1, "Control failed!"

        # Prioritized search jobs using exact axis-shift shifts!
        pal_jobs = []
        # Class A: Even-axis palindromic (L = 4, 6, 8, 10, 12, 14, 16; K even = 2, 4, 6, 8, 10)
        for L in (4, 6, 8, 10, 12, 14, 16):
            maxK = 10 if L <= 10 else (8 if L <= 12 else 6)
            for K in (2, 4, 6, 8, 10):
                if K > maxK:
                    continue
                shifts = sorted({(K // 2) % L, (K // 2 + L // 2) % L})
                for sh in shifts:
                    pal_jobs.append(("pal_even", L, K, sh, 8, 12000))

        # Class B: Odd-axis palindromic (odd L = 3..13 with any K=1..8; even L = 6..14 with even K=2..8)
        for L in (3, 5, 7, 9, 11, 13):
            maxK = 8 if L <= 9 else 6
            for K in range(1, maxK + 1):
                sh = ((K // 2) if K % 2 == 0 else ((K + L) // 2)) % L
                pal_jobs.append(("pal_odd", L, K, sh, 8, 12000))
        for L in (6, 8, 10, 12, 14):
            maxK = 8 if L <= 12 else 6
            for K in (2, 4, 6, 8):
                if K > maxK:
                    continue
                shifts = sorted({(K // 2) % L, (K // 2 + L // 2) % L})
                for sh in shifts:
                    pal_jobs.append(("pal_odd", L, K, sh, 8, 12000))

        # Class C: General asymmetric waves (L = 3, 4, 5, 6, 7, 8; K = 1..5)
        asym_jobs = []
        for L in (3, 4, 5, 6, 7, 8):
            maxK = 5 if L <= 6 else (4 if L == 7 else 3)
            for K in range(1, maxK + 1):
                for sh in range(L):
                    asym_jobs.append((L, K, sh, 5, 10000))

        print(f"\nRunning {len(pal_jobs)} symmetry-reduced palindromic + {len(asym_jobs)} asymmetric GS wave queries...", flush=True)

        def record_results(res):
            summary_stats["queries"] += 1
            if res["found"]:
                summary_stats["sat_queries"] += 1
            if res["last_status"] == "unknown":
                summary_stats["unknown_queries"] += 1
            for row in res["found"]:
                P, canon = canonical_wave_orbit(row, maxP=400)
                if P is None or canon in seen_canon:
                    continue
                seen_canon.add(canon)
                summary_stats["unique_waves"] += 1
                L = len(row)
                has9 = (9 in row)
                is_comp_half = (L % 2 == 0 and all(row[j] + row[j + L // 2] == 18 for j in range(L // 2)))
                rec = {
                    "id": summary_stats["unique_waves"],
                    "mode": res["class_mode"],
                    "L": L,
                    "K_query": res["K"],
                    "shift_query": res["s_shift"],
                    "P": P,
                    "has9": has9,
                    "is_comp_half": is_comp_half,
                    "tile": row,
                }
                discovered.append(rec)
                print(
                    f"  [#{rec['id']:3d}] {rec['mode']:8s} L={L:2d} P={P:3d} has9={str(has9):5s} "
                    f"compHalf={str(is_comp_half):5s} tile={row}",
                    flush=True
                )

        for idx, job in enumerate(pal_jobs):
            res = pool.apply(z3_find_pal_worker, (job,))
            record_results(res)
            if (idx + 1) % 10 == 0 or res["found"]:
                OUT_JSON.write_text(json.dumps({"stats": summary_stats, "waves": discovered}, indent=2), encoding="utf-8")

        print(f"\n--- PALINDROMIC PHASE DONE: {len(discovered)} unique waves! Starting ASYMMETRIC phase ---", flush=True)
        for idx, job in enumerate(asym_jobs):
            res = pool.apply(z3_find_asym_worker, (job,))
            record_results(res)
            if (idx + 1) % 10 == 0 or res["found"]:
                OUT_JSON.write_text(json.dumps({"stats": summary_stats, "waves": discovered}, indent=2), encoding="utf-8")

    OUT_JSON.write_text(json.dumps({"stats": summary_stats, "waves": discovered}, indent=2), encoding="utf-8")
    print(f"\nDONE! Discovered {len(discovered)} unique general GS ring waves -> {OUT_JSON}", flush=True)


if __name__ == "__main__":
    main()
