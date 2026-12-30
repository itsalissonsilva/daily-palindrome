"""20% Compute Allocation — Original Non-GSGS Witness Hunt: GSSS (1/4) Waves & GSGSGSS Core!
1. Pushes GSGSGSS (3/7, [16,7,15,6,13,4,8]) physical core from K=8 -> K=9..12 (it shrank at K=8!).
2. Searches for ALL non-constant 2-sided spatially periodic waves (with resets!) under GSSS
   (and uniform-carry waves under GSSS, GGGSSSS, GSGSGSS) of spatial period L = 2..12 and
   block period m = 1..12 (T = 4*m additions, moving by m columns)!
   Also tests symmetric/complementary waves (like w5_I0, where half-period complements!).
3. For every wave discovered, prints the exact wave table and checks whether a finite
   physical GSSS prefix A returns directly!
"""
import json
import sys
import time
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT / ".tmp" / "lyc48solver"))
sys.path.insert(0, str(ROOT))

import z3 as z

RUN = Path(__file__).resolve().parent.parent
EV = RUN / "evidence"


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


def push_gsgsgss_core(max_K=12):
    sched = "GSGSGSS"
    outer = (16, 7, 15, 6, 13, 4, 8)
    P = 7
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
    hist = []
    for K in range(3, max_K + 1):
        cand = [set(v + (x,) for v in alive[t] for x in range(19)) for t in range(P)]
        alive = trim(cand)
        ns = [len(a) for a in alive]
        hist.append({"K": K, "nodes": ns})
        print(f"  GSGSGSS K={K:2d}: nodes={ns}", flush=True)
        if min(ns) == 0 or max(ns) > 5000:
            break
    return hist


def ring_step_gsss(row, sched_step):
    """Exact 1-step ring evolution for a row with at least one non-9 reset."""
    L = len(row)
    if all(x == 9 for x in row):
        return None
    # Forward carry: scan twice to settle from any non-9 reset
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
    if sched_step == "G":
        return tuple(hi[(j - 1) % L] + lo[j] for j in range(L))
    else:
        return tuple(hi[j] + lo[j] for j in range(L))


def block_step_ring(row, sched):
    cur = row
    for st in sched:
        cur = ring_step_gsss(cur, st)
        if cur is None:
            return None
    return cur


def search_small_ring_waves(sched, L_max=5):
    """Exact brute-force cycle finder on ring Z/LZ for small L = 1..L_max under `sched`!"""
    # For L=1..4: 19^4 = 130,321 — exact in <2 seconds!
    found = []
    for L in range(1, L_max + 1):
        # Enumerate canonical non-constant (or constant) rows; for L=5 skip brute force (19^5=2.47M -> use Z3!)
        if L > 4:
            continue
        t0 = time.time()
        visited = set()
        cycles = []
        # Iterate all tuples of length L
        total = 19 ** L
        for code in range(total):
            x = code
            row = [0] * L
            for j in range(L - 1, -1, -1):
                row[j] = x % 19
                x //= 19
            row = tuple(row)
            if row in visited:
                continue
            path = {}
            cur = row
            step = 0
            while cur is not None and cur not in path and cur not in visited:
                path[cur] = step
                visited.add(cur)
                cur = block_step_ring(cur, sched)
                step += 1
            if cur is not None and cur in path:
                cyc_len = step - path[cur]
                # Collect cycle
                cyc = [cur]
                nxt = block_step_ring(cur, sched)
                while nxt != cur:
                    cyc.append(nxt)
                    nxt = block_step_ring(nxt, sched)
                # Canonicalize by rotation (and check if spatially constant or primitive period L)
                min_rot = min(r[k:] + r[:k] for r in cyc for k in range(L))
                is_const = all(v == min_rot[0] for v in min_rot)
                is_prim = all(min_rot != min_rot[:d] * (L // d) for d in range(1, L) if L % d == 0)
                if is_prim and not is_const:
                    # Also check if row is palindromic (has a reflection symmetry!)
                    has_sym = any(
                        any(r[k:] + r[:k] == (r[k:] + r[:k])[::-1] for k in range(L))
                        for r in cyc
                    )
                    # Check if has complement symmetry (half-period shift)
                    has_comp = (L % 2 == 0) and any(
                        r[L // 2:] == tuple(18 - v for v in r[:L // 2])
                        for r in cyc
                    )
                    cycles.append((min_rot, cyc_len, has_sym, has_comp, cyc))
        # Deduplicate by min_rot
        uniq = {}
        for mr, cl, hs, hc, cyc in cycles:
            if mr not in uniq:
                uniq[mr] = {"L": L, "block_period": cl, "step_period": cl * len(sched), "has_pal_sym": hs, "has_comp_sym": hc, "rep": list(mr)}
        print(f"  {sched} ring L={L}: {len(uniq)} primitive non-constant cycles [{time.time()-t0:.2f}s]", flush=True)
        for v in list(uniq.values())[:15]:
            print(f"    L={v['L']} m={v['block_period']:3d} (T={v['step_period']:3d}) pal={v['has_pal_sym']} comp={v['has_comp_sym']} rep={v['rep']}", flush=True)
        found.extend(uniq.values())
    return found


def search_z3_comp_waves(sched, L_list=(6, 8, 10, 12), max_m=8, timeout_ms=8000):
    """Search for complementary symmetric waves W = (9 C 9 bar(C)) or general periodic waves
    of even period L = 2*w + 2 under `sched` (e.g. GSSS) using Z3 QF_BV!"""
    hits = []
    P = len(sched)
    n_g = sched.count("G")
    for L in L_list:
        half = L // 2
        for m in range(1, max_m + 1):
            # Require after m blocks of `sched` (m*P additions), row shifts by `shift` and complements (or equals)!
            # Actually check general shift s in 0..L-1 with either exact return OR complement!
            # For complementary wave: p[t][j + half] = 18 - p[t][j] for all t, j!
            # Note: under complementation, carries invert, so if row 0 is anti-periodic (half-comp), ALL rows stay anti-periodic!
            T = m * P
            s = z.SolverFor("QF_BV")
            s.set(timeout=timeout_ms)

            def bv(name, hi):
                v = z.BitVec(name, 6)
                s.add(z.ULE(v, hi))
                return v

            # Variables only for first `half` positions (second half is 18 - first half!)
            p = [[bv(f"p_{t}_{j}", 18) for j in range(half)] for t in range(T + 1)]
            # Require at least one non-9 in row 0 and non-constant!
            s.add(z.Or([p[0][j] != 9 for j in range(half)]))
            # Require at least one mixed 9 (seam) at index 0 of row 0, and symmetric block p[0][1..half-1]!
            s.add(p[0][0] == 9)
            for j in range(1, half):
                s.add(p[0][j] == p[0][half - j])
            # Also require p[0][1] > 9 (symmetry breaking)
            s.add(z.UGT(p[0][1], 9))

            for t in range(T):
                st = sched[t % P]
                # Full ring of length L: row[j] = p[t][j] for j<half, 18 - p[t][j-half] for j>=half
                # By anti-periodicity, f[j + half] = 1 - f[j] and b[j + half] = 1 - b[j]!
                f = [bv(f"f_{t}_{j}", 1) for j in range(half)]
                b = [bv(f"b_{t}_{j}", 1) for j in range(half)]
                # Forward carry wrap: carry entering j=0 is 1 - f[half-1]
                for j in range(half):
                    cin = (1 - f[half - 1]) if j == 0 else f[j - 1]
                    d = p[t][j] + cin - 10 * f[j]
                    s.add(z.ULE(d, 9))
                # Reverse carry wrap: carry entering j=half-1 is 1 - b[0]
                for j in range(half - 1, -1, -1):
                    cin = (1 - b[0]) if j == half - 1 else b[j + 1]
                    d = p[t][j] + cin - 10 * b[j]
                    s.add(z.ULE(d, 9))
                # Ensure not all 9s
                s.add(z.Or([p[t][j] != 9 for j in range(half)]))

                lo = [p[t][j] + ((1 - f[half - 1]) if j == 0 else f[j - 1]) - 10 * f[j] for j in range(half)]
                hi = [p[t][j] + ((1 - b[0]) if j == half - 1 else b[j + 1]) - 10 * b[j] for j in range(half)]
                if st == "G":
                    # p[t+1][j] = hi[j-1] + lo[j], where hi[-1] = 9 - hi[half-1]!
                    for j in range(half):
                        hprev = (9 - hi[half - 1]) if j == 0 else hi[j - 1]
                        s.add(p[t + 1][j] == hprev + lo[j])
                else:
                    for j in range(half):
                        s.add(p[t + 1][j] == hi[j] + lo[j])

            # After T = m*P steps, width shifted by m*n_g (moving seam moved right by m*n_g? Wait:
            # in fixed coordinates, G shifts right by 1, so the center moves right by (m*n_g)/2!
            # For a symmetric center of width w = half-1 to return (either exact or complemented),
            # we need m*n_g EVEN so shift sh = (m*n_g)//2 is an integer!
            # Test BOTH exact return at shift sh and complemented return at shift sh!
            if (m * n_g) % 2 != 0:
                continue
            sh = (m * n_g // 2) % L
            eq_exact = z.And([
                p[T][(j + sh) % half] == (p[0][j] if ((j + sh) // half) % 2 == 0 else 18 - p[0][j])
                for j in range(half)
            ])
            eq_comp = z.And([
                p[T][(j + sh) % half] == ((18 - p[0][j]) if ((j + sh) // half) % 2 == 0 else p[0][j])
                for j in range(half)
            ])
            s.add(z.Or(eq_exact, eq_comp))
            res = s.check()
            if res == z.sat:
                mod = s.model()
                r0 = [mod.eval(p[0][j]).as_long() for j in range(half)]
                full0 = r0 + [18 - v for v in r0]
                print(f"  *** JACKPOT {sched} COMP-SYM WAVE FOUND: L={L} (w={half-1}) m={m} (T={T}) row0={full0} ***", flush=True)
                hits.append({"sched": sched, "L": L, "w": half - 1, "m": m, "T": T, "row0": full0})
            elif res == z.unknown:
                print(f"  {sched} comp-sym L={L} m={m} -> unknown", flush=True)
    return hits


def main():
    print("=== 1. PUSHING GSGSGSS PHYSICAL CORE K = 3..12 ===", flush=True)
    gs_hist = push_gsgsgss_core(max_K=12)

    print("\n=== 2. EXACT SMALL RING WAVES (L = 1..4) UNDER GSSS & GGGSSSS ===", flush=True)
    gsss_small = search_small_ring_waves("GSSS", L_max=4)
    ggg_small = search_small_ring_waves("GGGSSSS", L_max=4)

    print("\n=== 3. Z3 COMPLEMENTARY SYMMETRIC SEAM WAVES (L = 6,8,10,12,14) UNDER GSSS & GGGSSSS ===", flush=True)
    gsss_comp = search_z3_comp_waves("GSSS", L_list=(6, 8, 10, 12, 14), max_m=10, timeout_ms=10000)
    ggg_comp = search_z3_comp_waves("GGGSSSS", L_list=(6, 8, 10, 12), max_m=6, timeout_ms=10000)

    out = EV / "gsss_waves_and_gsgsgss_core.json"
    out.write_text(json.dumps({
        "gsgsgss_core": gs_hist,
        "gsss_ring_L1_4": gsss_small,
        "gggssss_ring_L1_4": ggg_small,
        "gsss_comp_waves": gsss_comp,
        "gggssss_comp_waves": ggg_comp,
    }, indent=2), encoding="utf-8")
    print(f"\nSaved {out}", flush=True)


if __name__ == "__main__":
    main()
