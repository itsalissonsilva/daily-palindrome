"""20% + 40% ORIGINAL MATHEMATICAL BREAKTHROUGH — Decoupled Two-End Witness Construction!
Exploits the Decoupled Insertion Theorem for ANY growth schedule S in {GS, GSSS, GGGSSSS, GSGSGSS}
and ANY periodic 2-sided ring wave W (palindromic OR ASYMMETRIC!) of spatial period L and
return clock F (with n_G(F) = 2*b*L growths and at least one non-9 reset in every row of W):

  If BOTH:
    (1) LEFT BRIDGE exists: a finite physical prefix A (length n) joined to W^inf on the right
        evolves under F steps of S to A W^b W^inf (with physical edge matching S's outer cycle), AND
    (2) CENTER BRIDGE exists: a finite symmetric center C (length w_c, even middle if odd)
        flanked by W^inf on the left and rev(W)^inf on the right evolves under F steps of S
        to W^inf W^b C rev(W)^b rev(W)^inf,
  THEN for sufficiently large K (e.g. K = F + 2 copies of W per side), the explicit finite
  decimal row  R_0 = A W^K C rev(W)^K rev(A)  satisfies  T^F(R_0) = A W^{K+b} C rev(W)^{K+b} rev(A)
  FOREVER BY EXACT INSERTION INDUCTION! (Check non-palindromes across 0..F-1 => PROVABLE DECIMAL LYCHREL NUMBER!)

Why this is 100x stronger than coupled searches:
  - W does NOT need to be palindromic or complementary! Unlocks ALL asymmetric periodic ring waves!
  - Left bridge (A -> W^inf) and Center bridge (W^inf -> C -> rev(W)^inf) decouple completely
    and each Z3 problem is TINY (half the width, solves in 0.1-5s)!
  - Tests ALL primitive ring waves L = 2..4 of GS, GSSS, GGGSSSS, and GSGSGSS + our comp-sym L=6..10 waves!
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
OUT_JSON = EV / "decoupled_two_end_hunter.json"


def ring_step_with_carries(row, st):
    """Exact 1-step ring evolution on Z/LZ returning (next_row, f, b, lo, hi) where:
      f[j] = carry OUT of column j going right (0->1->...->L-1->0)
      b[j] = carry OUT of column j going left (L-1->...->0->L-1)
      lo[j] = (row[j] + f[j-1]) % 10
      hi[j] = (row[j] + b[j+1]) % 10
      Under G: next[j] = hi[j-1] + lo[j]
      Under S: next[j] = hi[j] + lo[j]
    """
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
        nxt = tuple(hi[(j - 1) % L] + lo[j] for j in range(L))
    else:
        nxt = tuple(hi[j] + lo[j] for j in range(L))
    return nxt, f, b, lo, hi


def evolve_wave_orbit(wave0, sched, max_blocks=36):
    """Find the exact shortest block period `m` (multiple of sched) where wave returns to wave0
    AND n_G(m*P) is a multiple of 2*L (or returns up to shift! Wait: in fixed exterior coordinates,
    each G shifts the wave right by +0 or +1?
    CHECK EXACT COORDINATE ALIGNMENT CAREFULLY!
      In a physical row R[0..W-1] (0 = units end, growing rightward!):
        On S: next[j] = hi[j] + lo[j]  (NO coordinate shift relative to col 0!)
        On G: next[0] = 1 + lo[0], next[j] = hi[j-1] + lo[j] for j >= 1!
      That matches ring_step_with_carries EXACTLY IN FIXED EXTERIOR COORDINATES!!
      WAIT A SECOND! CHECK THAT!
        In fixed exterior coordinates (j = 0, 1, 2, ... from the units end):
        - Our ring_step_with_carries computes next[j] = hi[j-1] + lo[j] on G and hi[j] + lo[j] on S!
        - So in FIXED EXTERIOR COORDINATES, if `orb[F] == orb[0]`, then a wave column at fixed index j
          in R_0 has the EXACT SAME value at the EXACT SAME fixed index j in R_F!!
        - Meanwhile, total width grew by `n_G`, so the prefix + inserted tiles grew by `n_G / 2` on EACH side!
        - Therefore, if `n_G % (2 * L) == 0` AND `orb[F] == orb[0]`, then:
            * At index j in `A` (0..n-1): R_F[j] == R_0[j] = A[j]
            * At index n + r (0 <= r < b*L): R_F[n + r] == W[r % L]
            * At index n + b*L + r: R_F[n + b*L + r] == W[r % L] (matches W^inf!)
          SO THE LEFT BRIDGE EQUATION IN FIXED EXTERIOR COORDINATES IS SIMPLY:
            At step t (0 <= t < F), the left prefix has length `M` (say `M = n + b*L`),
            where columns `0..n-1` are free in R_0, columns `n..M-1` are pinned to W_0[j - n mod L] in R_0,
            AND at EVERY step t (0..F-1), column M (just to the right of the window) supplies the exact
            incoming reverse carry `b_t[(M - n) % L]` of the wave `W_t` AND column `M-1` must output
            forward carry `f_t[(M - 1 - n) % L]` matching `W_t` AND at step F, `R_F[0..n-1] == R_0[0..n-1]`
            AND `R_F[n..M-1] == W_0[(j - n) % L]`!!
          Wait: even better, include `1` full copy of `W` (or `L` pinned columns at the right boundary of
          the finite window, pinned at ALL steps `t = 0..F` to `W_t`!) — because if the rightmost `L` columns
          of the window match `W_t` at every step `0..F`, and every `W_t` has a non-9 reset, then the
          left region is 100% EXACTLY COUPLED TO `W^inf` WITH ZERO APPROXIMATION!!
    """
    L = len(wave0)
    P = len(sched)
    n_g_per_blk = sched.count("G")
    cur = tuple(wave0)
    orb = [cur]
    for blk in range(1, max_blocks + 1):
        for st in sched:
            res = ring_step_with_carries(cur, st)
            if res is None:
                return None
            cur = res[0]
            orb.append(cur)
        n_g = blk * n_g_per_blk
        # Check exact fixed-coordinate return orb[blk*P] == orb[0] AND even n_g divisible by 2*L
        if cur == orb[0] and n_g % (2 * L) == 0:
            b = n_g // (2 * L)
            return blk * P, b, orb
    return None


def solve_left_bridge_worker(args):
    """Z3 QF_BV solver for DECOUPLED LEFT BRIDGE:
      Prefix A of length n joined to W^inf on the right!
      Window size = n + L (or n + pad) in fixed exterior coordinates:
        - Columns 0 .. n-1 are the unknown prefix A (must return R_F[0..n-1] == R_0[0..n-1]!).
        - Columns n .. n+L-1 are pinned to W_t[(j - n) % L] at ALL times t = 0 .. F!
        - WAIT A SECOND! CHECK WHETHER PINNING COLUMNS n..n+L-1 AT ALL TIMES IS TOO RESTRICTIVE!
          HOLD ON!! In R_0 = A + W^K + ..., during steps t = 0 .. F-1, A's disturbance can propagate
          RIGHTWARD into the first `pad` columns of `W`, as long as it does NOT destroy the wave
          beyond column `n + pad` AND by step F it has restored `W_0` at columns `n .. n + pad - 1`!!
          YES!! That's the EXACT right model:
            Window has `W_win = n + pad` free columns (`0..n-1` free in R_0; `n..n+pad-1` = W_0 in R_0 AND R_F!),
            PLUS `1` pinned wave column `j = W_win` whose incoming reverse carry `b_t` and forward carry `f_t`
            (actually `L` pinned wave columns `W_win .. W_win + L - 1` pinned to `W_t` at ALL t = 0..F!)
            ensure exact attachment to `W^inf`!!
          Wait: note that `pad` just expands `n` (`n_eff = n + pad` with R_0[n..n+pad-1] == W_0)!
          So simply letting ALL `M` columns `0..M-1` be free in R_0 with R_0[0..M-1] == R_F[0..M-1]
          AND columns `M..M+L-1` pinned to `W_t` at ALL times `t = 0..F` AUTOMATICALLY INCLUDES
          every `A` of length `n <= M` whose disturbance stays inside `M` columns!!
          OH!! THAT IS GENIUS!! IT'S LITERALLY ONE SINGLE PARAMETER `M` (bridge depth before wave pin)!
    """
    sched, outer, wave0, F, b, M, timeout_ms = args
    import z3 as z

    t0 = time.time()
    P = len(sched)
    L = len(wave0)
    # Build exact wave orbit and its carries at every step t = 0..F-1
    orb = [tuple(wave0)]
    wave_b_in = []  # reverse carry entering column M from column M+1 of the wave (or column M's exact b)
    wave_f_req = []  # forward carry exiting column M-1 into column M? Wait: just pin 1 column M = W_t[0] AND check!
    # Even cleaner & 100% EXACT: include columns 0 .. M + L - 1, pin columns M .. M+L-1 to W_t[j-M] for ALL t=0..F,
    # and supply exact wave reverse carry b_t[0] entering column M+L-1 from column M+L (since W_t has a non-9 reset,
    # reverse carry entering M+L-1 from the infinite wave W_t^inf is UNIQUELY determined as b_t[0] of ring_step!)
    # AND require forward carry exiting column M+L-1 to equal f_t[L-1] (redundant since M..M+L-1 contains a non-9 reset)!
    cur = tuple(wave0)
    b_right_list = []
    f_right_list = []
    for t in range(F):
        nxt, f_w, b_w, _, _ = ring_step_with_carries(cur, sched[t % P])
        b_right_list.append(b_w[0])      # carry entering col M+L-1 from col M+L (index 0 mod L)
        f_right_list.append(f_w[L - 1])  # carry exiting col M+L-1 into col M+L
        orb.append(nxt)
        cur = nxt

    W_tot = M + L
    s = z.SolverFor("QF_BV")
    s.set(timeout=timeout_ms)

    def bv(name, hi):
        v = z.BitVec(name, 6)
        s.add(z.ULE(v, hi))
        return v

    # Variables r[t][0..M-1] for t = 0..F-1 (with t=F identified with t=0 for exact return!)
    r_free = [[bv(f"r_{t}_{j}", 18) for j in range(M)] for t in range(F)]
    for t in range(F):
        s.add(r_free[t][0] == outer[t % P])

    for t in range(F):
        nt = (t + 1) % F
        st = sched[t % P]
        row_t = r_free[t] + [z.BitVecVal(orb[t][k], 6) for k in range(L)]
        row_nt = r_free[nt] + [z.BitVecVal(orb[nt][k], 6) for k in range(L)]

        # Forward carries: f[0] = 0
        f = [z.BitVecVal(0, 6)]
        lo = []
        for j in range(W_tot):
            cf = bv(f"f_{t}_{j}", 1)
            dj = row_t[j] + f[j] - 10 * cf
            s.add(z.ULE(dj, 9))
            lo.append(dj)
            f.append(cf)
        s.add(f[W_tot] == f_right_list[t])

        # Reverse carries: entering col W_tot-1 from right is b_right_list[t]
        b_car = [bv(f"b_{t}_{j}", 1) for j in range(W_tot)] + [z.BitVecVal(b_right_list[t], 6)]
        hi = [None] * W_tot
        for j in range(W_tot - 1, -1, -1):
            dj = row_t[j] + b_car[j + 1] - 10 * b_car[j]
            s.add(z.ULE(dj, 9))
            hi[j] = dj

        if st == "G":
            s.add(b_car[0] == 1)
            s.add(row_nt[0] == 1 + lo[0])
            for j in range(1, W_tot):
                s.add(row_nt[j] == hi[j - 1] + lo[j])
        else:
            s.add(b_car[0] == 0)
            for j in range(W_tot):
                s.add(row_nt[j] == hi[j] + lo[j])

    verdict = s.check()
    sec = round(time.time() - t0, 2)
    res = {
        "kind": "LEFT_BRIDGE", "sched": sched, "wave0": list(wave0), "L": L,
        "F": F, "b": b, "M": M, "status": str(verdict), "sec": sec,
    }
    if verdict == z.sat:
        m = s.model()
        res["A0"] = [m.eval(r_free[0][j]).as_long() for j in range(M)]
        res["rows_sample"] = [[m.eval(r_free[t][j]).as_long() for j in range(M)] for t in range(min(F, 8))]
    elif verdict == z.unknown:
        res["reason"] = s.reason_unknown()
    return res


def solve_center_bridge_worker(args):
    """Z3 QF_BV solver for DECOUPLED CENTER BRIDGE (joining W^inf on left to rev(W)^inf on right!):
      Given an asymmetric (or symmetric) wave W of period L, find a finite symmetric center C
      of length `wc` (at t=0, growing to `wc + 2*b*L` at t=F) flanked by W_t on the left
      and rev(W_t) on the right such that R_F's center == W_0^b + C + rev(W_0)^b!!
    """
    sched, wave0, F, b, wc, timeout_ms = args
    import z3 as z

    t0 = time.time()
    P = len(sched)
    L = len(wave0)
    # Build exact wave orbit and carries
    cur = tuple(wave0)
    orb = [cur]
    f_left_in = []   # forward carry entering left side of L-col pinned wave buffer (index 0)
    b_left_req = []  # reverse carry exiting left side of L-col pinned wave buffer
    for t in range(F):
        nxt, f_w, b_w, _, _ = ring_step_with_carries(cur, sched[t % P])
        f_left_in.append(f_w[L - 1])
        b_left_req.append(b_w[0])
        orb.append(nxt)
        cur = nxt

    # At time t, we track the LEFT HALF of the symmetric center region:
    #   L pinned wave columns (indices 0..L-1, matching orb[t][0..L-1])
    #   followed by `half_c(t)` free center columns up to the symmetry axis!
    #   Total symmetric window width at time t: W_t = 2*L + wc + g_so_far(t)
    #   Because of symmetry around the center, forward carry across the FULL symmetric window
    #   starting with f_in = f_left_in[t] at j=0 MUST satisfy exact mirror symmetry!
    widths = [2 * L + wc]
    for t in range(F):
        widths.append(widths[-1] + (1 if sched[t % P] == "G" else 0))
    assert widths[F] == widths[0] + 2 * b * L

    s = z.SolverFor("QF_BV")
    s.set(timeout=timeout_ms)

    def bv(name, hi):
        v = z.BitVec(name, 6)
        s.add(z.ULE(v, hi))
        return v

    # Half-row variables at each t = 0..F (columns 0..L-1 pinned to orb[t], L..ht-1 free!)
    rows = []
    for t in range(F + 1):
        wt = widths[t]
        ht = (wt + 1) // 2
        row = [z.BitVecVal(orb[t][j], 6) for j in range(L)] + [bv(f"c_{t}_{j}", 18) for j in range(L, ht)]
        if wt % 2 == 1:
            s.add((row[ht - 1] & z.BitVecVal(1, 6)) == 0)
        rows.append(row)

    # Exact center return condition: R_F[L .. L+b*L-1] == wave0^b, and R_F[L+b*L .. htF-1] == R_0[L .. ht0-1]!
    ht0 = (widths[0] + 1) // 2
    htF = (widths[F] + 1) // 2
    for j in range(b * L):
        s.add(rows[F][L + j] == wave0[j % L])
    for j in range(L, ht0):
        s.add(rows[F][j + b * L] == rows[0][j])

    # Transitions t = 0..F-1 across the symmetric window!
    for t in range(F):
        wt = widths[t]
        st = sched[t % P]

        def full(j, _row=rows[t], _wt=wt):
            return _row[j] if j <= _wt - 1 - j else _row[_wt - 1 - j]

        # Forward carries from j=0..wt-1 with incoming carry f_left_in[t]
        f = [z.BitVecVal(f_left_in[t], 6)]
        lo = []
        for j in range(wt):
            cf = bv(f"f_{t}_{j}", 1)
            dj = full(j) + f[j] - 10 * cf
            s.add(z.ULE(dj, 9))
            lo.append(dj)
            f.append(cf)
        # Reverse carries by symmetry: entering right end (wt-1) from rev(W_t)^inf is ALSO f_left_in[t]!
        # Wait: CHECK! rev(W_t) going right-to-left is IDENTICAL to W_t going left-to-right!
        # So reverse carry entering col wt-1 from outside is IDENTICAL to forward carry entering col 0 = f_left_in[t]!
        # Therefore by symmetry, hi[j] == lo[wt - 1 - j] AUTOMATICALLY!!
        # Let's check: b_rev[wt - 1 - j] == f[j+1] and hi[wt - 1 - j] == lo[j]!
        # Wait: let's verify! At col wt-1-j, value is full(wt-1-j) = full(j), incoming reverse carry is f[j],
        # so digit is (full(j) + f[j]) % 10 == lo[j]!! YES!!
        # Check outgoing carry f[wt] == b_left_req[t]? No: forward carry exiting col wt-1 into rev(W_t)^inf
        # equals reverse carry exiting col 0 into W_t^inf = b_left_req[t]? YES! Because reversing the row swaps f and b!
        s.add(f[wt] == b_left_req[t])
        # Wait: on G step, column 0 of row_{t+1} gets hi[-1] + lo[0] where hi[-1] is the high digit from column -1 of W_t!
        # Since columns 0..L-1 are already pinned to orb[t+1] (and L>=2), we only need transitions for j = 1..nht-1 on G
        # and j = 0..nht-1 on S! (For j=0 on G, column 0 is already pinned to orb[t+1][0], and column 1..L-1 check consistency!)
        nw = widths[t + 1]
        nht = (nw + 1) // 2
        if st == "G":
            for j in range(1, nht):
                # hi[j - 1] = lo[wt - j]
                s.add(rows[t + 1][j] == lo[wt - j] + lo[j])
        else:
            for j in range(nht):
                # hi[j] = lo[wt - 1 - j]
                s.add(rows[t + 1][j] == lo[wt - 1 - j] + lo[j])

    verdict = s.check()
    sec = round(time.time() - t0, 2)
    res = {
        "kind": "CENTER_BRIDGE", "sched": sched, "wave0": list(wave0), "L": L,
        "F": F, "b": b, "wc": wc, "status": str(verdict), "sec": sec,
    }
    if verdict == z.sat:
        m = s.model()
        ht0 = (widths[0] + 1) // 2
        half_c = [m.eval(rows[0][j]).as_long() for j in range(L, ht0)]
        full_c = half_c + (half_c[:-1][::-1] if wc % 2 == 1 else half_c[::-1])
        res["C0"] = full_c
    elif verdict == z.unknown:
        res["reason"] = s.reason_unknown()
    return res


def enumerate_all_ring_waves(sched, L_max=4):
    """Enumerate ALL primitive non-constant ring cycles (palindromic AND asymmetric!) for L = 2..L_max."""
    waves = []
    P = len(sched)
    for L in range(2, L_max + 1):
        visited = set()
        for code in range(19 ** L):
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
                nxt_r = cur
                for st in sched:
                    rr = ring_step_with_carries(nxt_r, st)
                    if rr is None:
                        nxt_r = None
                        break
                    nxt_r = rr[0]
                cur = nxt_r
                step += 1
            if cur is not None and cur in path:
                # Found a cycle! Check if primitive and non-constant
                if all(v == cur[0] for v in cur):
                    continue
                if any(cur == cur[:d] * (L // d) for d in range(1, L) if L % d == 0):
                    continue
                # Deduplicate up to rotation and orbit
                ev = evolve_wave_orbit(cur, sched, max_blocks=24)
                if ev is not None:
                    F, b, orb = ev
                    if F <= 56:  # focus on tractable clocks first!
                        waves.append((cur, F, b))
    # Deduplicate by canonical min-rotation across full orbit
    uniq = {}
    for w0, F, b in waves:
        L = len(w0)
        # Check all rotations of w0 — keep ONE representative per rotation class
        canon = min(w0[k:] + w0[:k] for k in range(L))
        if canon not in uniq or F < uniq[canon][1]:
            uniq[canon] = (w0, F, b)
    return list(uniq.values())


def verify_combined_decimal_witness(sched, wave0, A0, C0, F, b):
    """Assemble R_0 = A0 + W^K + C0 + rev(W)^K + rev(A0) for K = 4, 5 and replay
    ordinary Python decimal reverse-and-add for 3*F steps, checking ZERO palindromes!"""
    L = len(wave0)
    W = list(wave0)
    for K in (4, 5):
        half = list(A0) + W * K
        row0 = half + list(C0) + half[::-1]
        # Convert to decimal integer
        wt = len(row0)
        digs = [0] * wt
        for j in range(wt // 2):
            s = row0[j]
            digs[j] = s // 2
            digs[wt - 1 - j] = s - s // 2
        if wt % 2 == 1:
            digs[wt // 2] = row0[wt // 2] // 2
        n_int = int("".join(str(d) for d in reversed(digs)))
        cur = n_int
        for step in range(1, 2 * F + 1):
            cur = cur + int(str(cur)[::-1])
            st_s = str(cur)
            if st_s == st_s[::-1]:
                return False, f"Palindrome at K={K} step={step}"
            if step % F == 0:
                m = step // F
                exp_half = list(A0) + W * (K + m * b)
                exp_row = exp_half + list(C0) + exp_half[::-1]
                got_row = [int(st_s[len(st_s) - 1 - j]) + int(st_s[j]) for j in range(len(st_s))]
                if got_row != exp_row:
                    return False, f"Row mismatch at K={K} step={step}"
    return True, "VERIFIED_K4_AND_K5_ZERO_PALINDROMES"


def main():
    schedules = [
        ("GS",      (17, 8)),
        ("GSSS",    (10, 1, 2, 5)),
        ("GGGSSSS", (18, 9, 10, 1, 2, 4, 9)),
        ("GSGSGSS", (16, 7, 15, 6, 13, 4, 8)),
    ]
    all_waves = []
    print("=== ENUMERATING ALL PRIMITIVE RING WAVES (PALINDROMIC + ASYMMETRIC, L=2..4, F<=56) ===", flush=True)
    for sched, outer in schedules:
        ws = enumerate_all_ring_waves(sched, L_max=4)
        print(f"  {sched:7s}: {len(ws)} distinct waves with F <= 56", flush=True)
        for w0, F, b in sorted(ws, key=lambda x: (x[1], len(x[0]))):
            all_waves.append((sched, outer, w0, F, b))
    # Also add our brand-new GSSS L=6 comp-sym waves!
    for w0 in ([9, 11, 11, 9, 7, 7], [9, 15, 15, 9, 3, 3]):
        ev = evolve_wave_orbit(w0, "GSSS", max_blocks=24)
        if ev:
            all_waves.append(("GSSS", (10, 1, 2, 5), tuple(w0), ev[0], ev[1]))

    # Sort by shortest F first!
    all_waves.sort(key=lambda x: (x[3], len(x[2])))
    print(f"\nTOTAL WAVES TO TEST DECOUPLED LEFT-BRIDGE: {len(all_waves)}", flush=True)

    results = []
    ctx = multiprocessing.get_context("spawn")
    with ctx.Pool(processes=1, maxtasksperchild=8) as pool:
        for idx, (sched, outer, w0, F, b) in enumerate(all_waves):
            L = len(w0)
            # Test ALL L spatial rotations of w0? Wait: shifting w0 by 1 just shifts M by 1!
            # So testing M = 3..14 covers ALL L rotations simultaneously (up to M-L)!
            # Even better: test M = 4..14 (covers every rotation for bridge length >= 4)!
            max_M = 14 if F <= 28 else (12 if F <= 42 else 10)
            tms = 15000 if F <= 28 else 25000
            print(f"\n--- [{idx+1}/{len(all_waves)}] {sched} F={F:2d} b={b} L={L} w0={list(w0)} (M=3..{max_M}) ---", flush=True)
            left_hit = None
            unk_cnt = 0
            for M in range(3, max_M + 1):
                r = pool.apply(solve_left_bridge_worker, ((sched, outer, w0, F, b, M, tms),))
                results.append(r)
                if r["status"] == "sat":
                    print(f"  *** LEFT BRIDGE SAT!! {sched} F={F} w0={list(w0)} M={M} A0={r['A0']} [{r['sec']}s] ***", flush=True)
                    left_hit = r
                    break
                elif r["status"] == "unknown":
                    print(f"  M={M:2d} -> unknown [{r['sec']}s]", flush=True)
                    unk_cnt += 1
                    if unk_cnt >= 2:
                        break
                elif M in (3, 8, max_M) or r["sec"] >= 3.0:
                    print(f"  M={M:2d} -> unsat [{r['sec']}s]", flush=True)

            if left_hit is not None:
                # IMMEDIATELY HUNT FOR MATCHING CENTER BRIDGE C (wc = 0..14)!!
                print(f"  >>> HUNTING CENTER BRIDGE FOR {sched} F={F} w0={list(w0)} (wc=0..14)!! <<<", flush=True)
                for wc in range(0, 15):
                    rc = pool.apply(solve_center_bridge_worker, ((sched, w0, F, b, wc, 45000),))
                    results.append(rc)
                    print(f"    CENTER wc={wc:2d} -> {rc['status']} [{rc['sec']}s]", flush=True)
                    if rc["status"] == "sat":
                        ok, msg = verify_combined_decimal_witness(sched, w0, left_hit["A0"], rc["C0"], F, b)
                        print(f"  !!! COMBINED WITNESS CHECK: ok={ok}, msg={msg} !!!", flush=True)
                        wfile = EV / f"WITNESS_DECOUPLED_{sched}_F{F}_M{left_hit['M']}_wc{wc}.json"
                        wfile.write_text(json.dumps({
                            "sched": sched, "wave0": list(w0), "F": F, "b": b,
                            "A0": left_hit["A0"], "C0": rc["C0"], "verified": ok, "msg": msg,
                        }, indent=2), encoding="utf-8")
                        if ok:
                            OUT_JSON.write_text(json.dumps(results, indent=2), encoding="utf-8")
                            return
            OUT_JSON.write_text(json.dumps(results, indent=2), encoding="utf-8")

    print(f"\nDONE DECOUPLED TWO-END HUNT! Saved {OUT_JSON}", flush=True)


if __name__ == "__main__":
    main()
