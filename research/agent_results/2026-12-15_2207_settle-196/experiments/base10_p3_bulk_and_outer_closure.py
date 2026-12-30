"""Inspect ALL Base-10 period-3 (and period-1, 2) bulk SCCs for realizable (S, G) cycles
(containing >=1 G, >=1 S, avoiding GGGG and SSSS) and test whether ANY Base-10 periodic bulk
admits a self-reproducing outer prefix (like Base 2's 10110 or Base 4's 3333)!
"""

from __future__ import annotations

from collections import deque
import json
from pathlib import Path
from typing import Dict, List, Set, Tuple

from periodic_bulk_lychrel_classifier import canonical_rot, step_bulk


def find_valid_sg_cycles_in_base10_p3() -> dict:
    b = 10
    p = 3
    from itertools import product

    nodes: List[Tuple[int, ...]] = []
    seen: Set[Tuple[int, ...]] = set()
    for P in product(range(19), repeat=p):
        c = canonical_rot(P)
        if c not in seen:
            seen.add(c)
            nodes.append(c)

    # IMPORTANT: Track EXACT rotation (NOT quotiented by rotation!), because outer prefix
    # attaches at a FIXED phase of the bulk! Under G, the bulk shifts by 0 or 1 mod p,
    # while the outer prefix grows by 1, so we track exact tuples P in {0..18}^3!
    all_P = list(product(range(19), repeat=p))
    # Build exact directed graph on ALL 19^3 = 6859 exact tuples P (labeled by step S or G)
    # Wait: for P != (9,9,9), step_bulk returns a UNIQUE next tuple for S and UNIQUE for G!
    adj_S: Dict[Tuple[int, ...], List[Tuple[int, ...]]] = {}
    adj_G: Dict[Tuple[int, ...], List[Tuple[int, ...]]] = {}
    for P in all_P:
        adj_S[P] = [Pn for Pn, _, _ in step_bulk(P, b, "S")]
        adj_G[P] = [Pn for Pn, _, _ in step_bulk(P, b, "G")]

    # Check ALL short schedules w in {S, G}^L (L = 2..12) that are valid (no GGGG, no SSSS, has G and S)
    # Wait: a valid outer cycle of period L has schedule w of length L (with g >= 1 growths and s >= 1 stays).
    # For a bulk P to reproduce after schedule w (shifting by `g` positions relative to outer prefix!
    # Wait: let's check exact phase shift of bulk after `g` growths and `s` stays!!):
    # At column i (measuring from outer boundary i = 0):
    #   Under S: row'[i] = y_i + y_{W-1-i}, which comes from P[i] and P[i] -> NO shift in i!
    #   Under G: row'[i] = y_i + y_{W-i}, which comes from P[i] and P[i-1] -> wait:
    #     In our `step_bulk(P, b, 'G')`, we ALREADY computed `Pn[i]` AT THE SAME INDEX `i` from the outer boundary!!
    #     Wait: verify that!
    #     At index i from outer boundary:
    #       y_i = (row[i] + c_lo[i]) % 10
    #       y_{W-i} = y_{W-1-(i-1)} = (row[i-1] + c_hi[i-1]) % 10
    #       row'[i] = y_i + y_{W-i} = lo_d[i] + hi_d[(i-1)%p]!!
    #     YES!! `step_bulk` ALREADY gives the exact bulk AT FIXED INDEX `i` from the outer boundary!
    #     And what if the outer prefix grows by `g` columns over the cycle, so the bulk starts `g` columns
    #     FURTHER IN? Then the bulk starting at `L_0 + g` has phase shifted by `+g mod p` — OR if the
    #     outer prefix stays at fixed length `L_0` and absorbs `g` columns into the bulk, wait:
    #     the total half-width grows by `g/2` per cycle (so `k` increases by `g/(2p)` — needs `2p | g` for
    #     an integer shift of `k`, or `p | g` for a half-width shift by `g`!).
    #     Specifically, if the outer prefix has FIXED length `L_0` (like Base 2: `10 1^k` -> `10 1^{k+1}`),
    #     then the bulk starts at the SAME index `i = L_0`, so we just need `P` to return to `P` (exact equality)
    #     after schedule `w`! (And the extra `g` columns are pushed toward the CENTER!).
    # Let's check BOTH exact return `Pn == P` AND shifted return `Pn == rot(P)` for ALL valid schedules of length 2..10!

    def valid_cyclic_sched(w: str) -> bool:
        if "G" not in w or "S" not in w:
            return False
        ww = w + w
        if "GGGG" in ww or "SSSS" in ww:
            return False
        # Avoid duplicates up to cyclic rotation
        rots = [w[i:] + w[:i] for i in range(len(w))]
        return w == min(rots)

    print("=== Checking ALL valid cyclic schedules of length 2..8 on 19^3 period-3 bulks ===", flush=True)
    sched_hits = []
    for L in range(2, 9):
        scheds = []
        for mask in range(1 << L):
            w = "".join("G" if (mask >> i) & 1 else "S" for i in range(L))
            if valid_cyclic_sched(w):
                scheds.append(w)
        # For each schedule, find all fixed points P (exact and up to rotation) where P is NOT constant (period 1)
        exact_nonconst_cycles = []
        rot_nonconst_cycles = []
        for w in scheds:
            # Skip (9,9,9) ambiguity by tracking set of states; for non-const P, deterministic!
            for P in all_P:
                if P[0] == P[1] == P[2]:
                    continue
                cur = P
                ok_det = True
                orbit = [P]
                avoids_F = any(v >= 10 for v in P)
                for ch in w:
                    nxts = adj_G[cur] if ch == "G" else adj_S[cur]
                    if len(nxts) != 1:
                        ok_det = False
                        break
                    cur = nxts[0]
                    if cur[0] == cur[1] == cur[2]:
                        ok_det = False
                        break
                    orbit.append(cur)
                    if all(v <= 9 for v in cur):
                        avoids_F = False
                if not ok_det:
                    continue
                if cur == P:
                    exact_nonconst_cycles.append((w, P, avoids_F, orbit[:-1]))
                elif canonical_rot(cur) == canonical_rot(P):
                    rot_nonconst_cycles.append((w, P, cur, avoids_F, orbit[:-1]))
        print(
            f"  Length L={L} ({len(scheds):2d} valid scheds): exact non-const p=3 cycles={len(exact_nonconst_cycles):4d} "
            f"(avoids_F={sum(1 for x in exact_nonconst_cycles if x[2]):3d}) | "
            f"rot-shifted={len(rot_nonconst_cycles):4d} (avoids_F={sum(1 for x in rot_nonconst_cycles if x[3]):3d})",
            flush=True,
        )
        # Show samples of avoids_F exact cycles!
        seen_orb = set()
        for w, P, af, orb in exact_nonconst_cycles:
            if af:
                key = (w, min(orb))
                if key not in seen_orb:
                    seen_orb.add(key)
                    if len(seen_orb) <= 6:
                        print(f"    EXACT avoids_F: sched={w} orbit={orb}", flush=True)
        for w, P, cur, af, orb in rot_nonconst_cycles:
            if af:
                key = (w, canonical_rot(min(orb)))
                if key not in seen_orb:
                    seen_orb.add(key)
                    if len(seen_orb) <= 10:
                        print(f"    ROT   avoids_F: sched={w} P={P} -> {cur}", flush=True)
        sched_hits.append({
            "L": L,
            "num_scheds": len(scheds),
            "exact_count": len(exact_nonconst_cycles),
            "exact_avoids_F": sum(1 for x in exact_nonconst_cycles if x[2]),
            "rot_count": len(rot_nonconst_cycles),
            "rot_avoids_F": sum(1 for x in rot_nonconst_cycles if x[3]),
            "samples_exact_avoids_F": [
                {"w": w, "orbit": [list(x) for x in orb]}
                for w, P, af, orb in exact_nonconst_cycles if af
            ][:15],
        })
    return {"base10_p3_sg_cycles": sched_hits}


def test_outer_prefix_closure_on_p3_bulk() -> dict:
    """For the cleanest avoids_F period-3 bulks (e.g. from exact SG cycles above, PLUS [18,18,18]!),
    test if ANY outer prefix A (length 1..5) + infinite periodic bulk P^inf enters a finite outer cycle!
    WAIT A SECOND! Because P != (9,9,9), the carry entering from the bulk on the HIGH side `c_hi_in`
    is 100% FIXED BY `P`!
    Let's verify! At the boundary between outer prefix A (length L) and bulk P^inf:
      - Low side: carry exits A into P[0], which resets within <= 2 steps of P anyway!
        Wait: so the first 1-2 cells of P might get perturbed by c_lo exiting A, which just becomes
        part of A (extending A by 1-2 cells)!
      - High side: carry exits P into A[L-1] — and since P is periodic and resets carries, the high-side
        carry entering A[L-1] from P is **EXACTLY `c_hi(P)[p-1]`** (wait: `c_hi` propagates backward
        from `P[0]` into `A[L-1]`, so the carry exiting `P[0]` leftward is `(P[0] + c_hi[0]) // 10 = c_hi[p-1]`!!)!
    THAT MEANS THE OUTER PREFIX `A` EVOLVES AS A 100% EXACT FINITE DETERMINISTIC SYSTEM!!
    We can literally simulate `A + P^k` (for large k = 15) and check if the prefix stabilizes into a cycle!!
    """
    print("\n=== Testing Outer Prefix Stabilization on Base-10 Period-1 & Period-3 Bulks ===", flush=True)
    # Wait: test ALL period-1 bulks ([0], [18], [6], [2], ...) and ALL exact avoids_F period-3 cycles!
    # First check [18]^k (period 1, avoids_F = True!! Wait: why didn't we check [18]^k earlier?!
    # Because [18]^k has c_lo = 1, c_hi = 1, so lo_d = 9, hi_d = 9 -> row' = 18 under BOTH S and G!!).
    # WHOA!! WAIT A SECOND!! CHECK `[18]^k` RIGHT NOW!!
    # In `[18]^k`, BOTH digits are 9 (`999...999`), so `row = [18, 18, 18, ...]`!
    # Under ANY carry `c_in = 1`, `18 + 1 = 19` -> digit `9`, carry `1`!
    # Under `c_in = 0`, `18 + 0 = 18` -> digit `8`, carry `1` (resets immediately to `c = 1` at the next column!!)!
    # So `[18]^k` IS A FIXED POINT OF BOTH `S` AND `G` THAT AVOIDS `F` FOREVER!!
    # Wait: if you put ANY outer prefix `A` in front of `18^k`, what happens?! Let's simulate `A + [18]*40`!

    def sim_outer_with_bulk(A: Tuple[int, ...], bulk: Tuple[int, ...], steps: int = 80) -> Tuple[bool, int, int, str]:
        """Simulate symmetric row = A + bulk*30 + rev(A) (wait: just simulate the OUTER HALF with exact high-carry
        from the bulk, by keeping a buffer of `bulk` of length 60 and tracking the exact prefix where it differs from
        the evolving bulk!).
        Even simpler & 100% exact: build actual palindrome-row `r = list(A) + list(bulk)*35 + list(A)[::-1]`
        (so total width ~ 2*len(A) + 35*len(bulk) >= 110), run exact `row -> row'` for `steps` steps!
        At each step, strip the trailing steady-state bulk from the half-row to see the EXACT outer defect length!
        """
        r = list(A) + list(bulk) * 40 + list(A)[::-1]
        cur_bulk = bulk
        seen_defects: Dict[Tuple[Tuple[int, ...], Tuple[int, ...]], int] = {}
        sched = []
        for t in range(steps):
            W = len(r)
            if all(v <= 9 for v in r):
                return (False, t, -1, "HIT_F:" + "".join(sched))
            # Exact row -> row' forward step!
            y = [0] * (W + 1)
            c = 0
            for i in range(W):
                s = r[i] + c
                y[i] = s % 10
                c = s // 10
            if c == 1:
                y[W] = 1
                W2 = W + 1
                step = "G"
            else:
                W2 = W
                step = "S"
            sched.append(step)
            r2 = [y[i] + y[W2 - 1 - i] for i in range(W2)]
            # Find steady-state bulk of r2 (from the middle of the half-row, index W2//4)
            p = len(bulk)
            mid = W2 // 4
            # Align to mod p
            mid = (mid // p) * p
            nbulk = tuple(r2[mid : mid + p])
            # Extract defect prefix: longest prefix where r2[i] != nbulk[i % p] (up to last mismatch before mid)
            last_mm = -1
            for i in range(mid):
                if r2[i] != nbulk[i % p]:
                    last_mm = i
            defect = tuple(r2[: last_mm + 1])
            if len(defect) > 25:
                return (False, t, len(defect), "BLEW_UP")
            key = (defect, nbulk)
            if key in seen_defects:
                return (True, seen_defects[key], t - seen_defects[key], "".join(sched[seen_defects[key] : t + 1]))
            seen_defects[key] = t
            r = r2
            cur_bulk = nbulk
        return (False, steps, len(defect), "NO_CYCLE")

    # Test 1: ALL outer prefixes of length 1..3 on bulk = (18,)!!
    print("  [Test 1] Bulk = (18,): testing ALL outer prefixes A of length 1..3 (18 * 19^2 = 6,498 prefixes)...", flush=True)
    cycles_18 = []
    max_surv_18 = (0, None, "")
    for a0 in range(1, 19):
        for a1 in range(19):
            for a2 in range(19):
                A = (a0, a1, a2)
                ok, t0, per, sc = sim_outer_with_bulk(A, (18,), steps=40)
                if ok:
                    cycles_18.append((A, t0, per, sc))
                elif t0 > max_surv_18[0]:
                    max_surv_18 = (t0, A, sc)
    print(f"    Bulk (18,): cycles found = {len(cycles_18)} | max survival before blowup/F = {max_surv_18}", flush=True)
    if cycles_18:
        print(f"    SAMPLES: {cycles_18[:10]}", flush=True)

    # Test 2: Bulk = (0,) (all-zero bulk — wait: can outer defect keep carrying forever while bulk is 0^k?!
    # Wait: if bulk is 0^k, every carry from outer defect dies in 1 step, so the outer defect expands inward? Let's check!)
    print("  [Test 2] Bulk = (0,): testing ALL outer prefixes A of length 1..3...", flush=True)
    cycles_0 = []
    max_surv_0 = (0, None, "")
    for a0 in range(1, 19):
        for a1 in range(19):
            for a2 in range(19):
                A = (a0, a1, a2)
                ok, t0, per, sc = sim_outer_with_bulk(A, (0,), steps=40)
                if ok:
                    cycles_0.append((A, t0, per, sc))
                elif t0 > max_surv_0[0]:
                    max_surv_0 = (t0, A, sc)
    print(f"    Bulk (0,): cycles found = {len(cycles_0)} | max survival = {max_surv_0}", flush=True)
    if cycles_0:
        print(f"    SAMPLES: {cycles_0[:10]}", flush=True)

    # Test 3: Period-3 bulks (7,9,11), (5,9,13), (8,10,9), (3,15,6), (6,6,6), (12,12,12) with ALL length 1..2 prefixes!
    print("  [Test 3] Period-3 & cycling period-1 bulks: testing ALL outer prefixes A of length 1..2...", flush=True)
    p3_res = {}
    for bulk in [(7, 9, 11), (9, 11, 7), (11, 7, 9), (5, 9, 13), (9, 13, 5), (8, 10, 9), (3, 15, 6), (6,), (12,), (2,), (10,)]:
        cycs = []
        max_s = (0, None, "")
        for a0 in range(1, 19):
            for a1 in range(19):
                A = (a0, a1)
                ok, t0, per, sc = sim_outer_with_bulk(A, bulk, steps=40)
                if ok:
                    cycs.append((A, t0, per, sc))
                elif t0 > max_s[0]:
                    max_s = (t0, A, sc)
        print(f"    Bulk {str(bulk):12s}: cycles={len(cycs):3d} | max_surv={max_s}", flush=True)
        if cycs:
            print(f"      SAMPLES: {cycs[:5]}", flush=True)
        p3_res[str(bulk)] = {"cycles": len(cycs), "samples": cycs[:5], "max_surv": max_s}

    return {"bulk_18_cycles": len(cycles_18), "bulk_0_cycles": len(cycles_0), "other_bulks": p3_res}


def main() -> None:
    r1 = find_valid_sg_cycles_in_base10_p3()
    r2 = test_outer_prefix_closure_on_p3_bulk()
    ev_dir = Path(__file__).resolve().parent.parent / "evidence"
    (ev_dir / "base10_p3_bulk_and_outer_closure.json").write_text(
        json.dumps({"sg_cycles": r1, "outer_closure": r2}, indent=2), encoding="utf-8"
    )
    print("\nSaved evidence/base10_p3_bulk_and_outer_closure.json.", flush=True)


if __name__ == "__main__":
    main()
