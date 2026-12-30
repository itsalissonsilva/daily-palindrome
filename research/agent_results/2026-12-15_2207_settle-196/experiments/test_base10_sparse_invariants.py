"""Search for self-similar / periodic sparse regular forward invariants `A 0^k C` (and `A 9^k C`)
in base 2 (positive control: 10110) AND base 10!

Why this matters for settling 196 / base-10 Lychrel:
  Every known proven Lychrel number in bases 2, 4, 11, 17, 20, 26 works via a self-reproducing
  regular template `A B^k C` whose bulk `B^k` grows while outer `A` and center `C` cycle without
  ever hitting a palindrome / carry-free row F!
  Here we test:
  1. Positive control in base 2: verify `10110` (digits 1,0,1,1,0) hits a period-4 cycle of
     width +2 on the `0^*` bulk (`10[0]*11[0]*` style).
  2. In base 10:
     (a) Exhaustive analysis of ALL period-1 bulk fixed/periodic points `b^infty` (b in 0..18)
         under G and S transitions!
     (b) Exhaustive search over outer sparse prefixes `A 0^infty` (digit pairs (hi_i, lo_i) of
         length L = 1..3, i.e., `100^L` -> actually folded pair sums `p_0..p_{L-1}` in {0..18}^L
         with `0^infty` bulk!) for ANY finite-period outer cycle with positive width growth (G steps)
         and NO carry-free row F!
     (c) Direct search over 4- to 6-digit base-10 seeds `n` padded with zeros (`hi + 0^k + mid + 0^k + lo`)
         to check if ANY sparse base-10 seed reproduces its own template after m <= 24 steps!
"""

from __future__ import annotations

import json
from pathlib import Path
import time
from typing import Dict, List, Optional, Set, Tuple


def rev_add_base(digits_msd: List[int], base: int) -> List[int]:
    """Exact reverse-and-add on MSD-first digit list in arbitrary base b."""
    n = len(digits_msd)
    carry = 0
    out_lsd: List[int] = []
    for i in range(n - 1, -1, -1):
        s = digits_msd[i] + digits_msd[n - 1 - i] + carry
        carry, d = divmod(s, base)
        out_lsd.append(d)
    if carry:
        out_lsd.append(carry)
    return out_lsd[::-1]


def test_base2_control() -> Dict[str, object]:
    """Verify classic base-2 Lychrel self-reproducing template `10[0^k]11[0^k]0`?
    Actually the famous Sprague/Vaughn base-2 pattern is:
      `10 110` -> `10110` (22): let's trace `10110` in base 2!
    """
    print("=== 1. Base-2 Positive Control (10110) ===", flush=True)
    cur = [1, 0, 1, 1, 0]
    hist = []
    for t in range(13):
        s = "".join(str(d) for d in cur)
        is_pal = (s == s[::-1])
        hist.append((t, len(cur), s, is_pal))
        if t <= 12:
            print(f"  t={t:2d} (W={len(cur):2d}): {s} pal={is_pal}", flush=True)
        cur = rev_add_base(cur, 2)
    return {"base2_10110_trace": hist}


def analyze_base10_period1_bulk() -> Dict[str, object]:
    """Analyze ALL period-1 folded bulk waves `b^infty` (b in 0..18) in base 10!
    For a bi-infinite constant folded row `b^infty` with constant carry `c in {0, 1}`:
      - Under `S`: low digit l = (b+c)%10, carry out = (b+c)//10 MUST equal c!
        high digit z = (b+c)%10 = l, so output bulk is `(2*l)^infty`!
      - Under `G`: low digit l = (b+c)%10, carry out = (b+c)//10 MUST equal c!
        previous high digit h = z = l, so output bulk is STILL `(2*l)^infty`!
    WAIT: what if the carry alternates `0, 1, 0, 1` (period 2 carry on period 1 bulk)?
    Check BOTH period-1 and period-2 carry cycles on period-1 bulk!
    """
    print("\n=== 2. Base-10 Period-1 Folded Bulk Cycles ===", flush=True)
    edges_p1 = {}
    for b in range(19):
        outs = []
        for c in (0, 1):
            c_out, l = divmod(b + c, 10)
            if c_out == c:
                outs.append((c, 2 * l))
        edges_p1[b] = outs
    # Find cycles in the period-1 bulk graph!
    cycles = []
    for start in range(19):
        # Simple DFS for directed cycles
        path = [start]
        seen = {start}
        stack = [(start, [start])]
        while stack:
            u, p = stack.pop()
            for _, v in edges_p1[u]:
                if v == start:
                    cycles.append(p)
                elif v not in p and len(p) < 10:
                    stack.append((v, p + [v]))
    # Canonicalize cycles
    uniq = sorted({tuple(min(c[i:] + c[:i] for i in range(len(c)))) for c in cycles})
    print(f"  Period-1 bulk edges: {edges_p1}", flush=True)
    print(f"  Period-1 bulk cycles: {uniq}", flush=True)
    return {"edges_p1": edges_p1, "cycles_p1": [list(x) for x in uniq]}


def search_base10_zero_bulk_outer_cycles() -> Dict[str, object]:
    """CRITICAL TEST: Can a base-10 folded outer prefix `A` on a `0^infty` bulk cycle under T?!
    Look closely at what happens to `A 0^infty` (where A = (p_0, ..., p_{L-1}) with p_i in 0..18, p_0 >= 1):
      - Under `S` (no carry out of col 0):
        c_L = 0 (since bulk is 0^infty, carry from right is 0!).
        Going right-to-left: for high half, carry from inside `0^infty` is 0, so z_i = (p_i + e_{i+1})%10, e_i = (p_i + e_{i+1})//10.
        Going left-to-right: for low half, a_0 = 0, l_i = (p_i + a_i)%10, a_{i+1} = (p_i + a_i)//10.
        At col L: if a_L == 1, then output col L gets l_L = 1, z_L = 0 => q_L = 1 (prefix grows inward by 1!).
      - Under `G` (carry out e_0 == 1 at col 0!):
        Output shifts high half right by 1!
        q_0 = 1 + l_0; q_i = z_{i-1} + l_i for i = 1..L-1; q_L = z_{L-1} + a_L!
        NOTE: Because `A 0^infty` is a COMPLETE forward deterministic dynamical system (independent of the
        center as long as `0^k` is wide enough!), EVERY finite prefix `A` evolves DETERMINISTICALLY!
    Let's trace ALL outer prefixes `A` of length L = 1, 2, 3 (and trim trailing 0s!) up to 60 steps
    to see if ANY `A` enters a BOUNDED-LENGTH cycle (length <= 12) with at least one `G` step!!
    """
    print("\n=== 3. Exhaustive Search for Bounded-Length Outer Cycles on `0^infty` Bulk (Base 10) ===", flush=True)

    def step_outer_zero_bulk(A: Tuple[int, ...]) -> Tuple[Tuple[int, ...], str]:
        L = len(A)
        # Right-to-left carries e_i (e_L = 0)
        e = [0] * (L + 1)
        z = [0] * L
        for i in range(L - 1, -1, -1):
            e[i], z[i] = divmod(A[i] + e[i + 1], 10)
        # Left-to-right carries a_i (a_0 = 0)
        a = [0] * (L + 1)
        l = [0] * L
        for i in range(L):
            a[i + 1], l[i] = divmod(A[i] + a[i], 10)
        if e[0] == 1:
            # Growth!
            q = [1 + l[0]] + [z[i - 1] + l[i] for i in range(1, L)] + [z[L - 1] + a[L]]
            mode = "G"
        else:
            q = [z[i] + l[i] for i in range(L)] + ([a[L]] if a[L] else [])
            mode = "S"
        while len(q) > 1 and q[-1] == 0:
            q.pop()
        return tuple(q), mode

    # First check base 2 positive control!
    def step_outer_zero_bulk_base2(A: Tuple[int, ...]) -> Tuple[Tuple[int, ...], str]:
        L = len(A)
        e = [0] * (L + 1)
        z = [0] * L
        for i in range(L - 1, -1, -1):
            e[i], z[i] = divmod(A[i] + e[i + 1], 2)
        a = [0] * (L + 1)
        l = [0] * L
        for i in range(L):
            a[i + 1], l[i] = divmod(A[i] + a[i], 2)
        if e[0] == 1:
            q = [1 + l[0]] + [z[i - 1] + l[i] for i in range(1, L)] + [z[L - 1] + a[L]]
            mode = "G"
        else:
            q = [z[i] + l[i] for i in range(L)] + ([a[L]] if a[L] else [])
            mode = "S"
        while len(q) > 1 and q[-1] == 0:
            q.pop()
        return tuple(q), mode

    # Test base-2 outer prefixes of length <= 4!
    b2_cycles = []
    for p0 in (1, 2):
        for p1 in (0, 1, 2):
            for p2 in (0, 1, 2):
                cur = (p0, p1, p2)
                seen: Dict[Tuple[int, ...], int] = {}
                modes = []
                for t in range(40):
                    if len(cur) > 12:
                        break
                    if cur in seen:
                        c0 = seen[cur]
                        cyc_m = "".join(modes[c0:])
                        if "G" in cyc_m:
                            b2_cycles.append((cur, cyc_m))
                        break
                    seen[cur] = t
                    cur, m = step_outer_zero_bulk_base2(cur)
                    modes.append(m)
    print(f"  Base-2 control `A 0^infty` bounded G-cycles found: {len(b2_cycles)} (sample={b2_cycles[:4]})", flush=True)

    # Now EXHAUSTIVE base-10 search for ALL length 1..3 outer prefixes (18*19*19 = 6,498)!
    t0 = time.perf_counter()
    b10_cycles = []
    b10_slow_growth = []  # length <= 14 after 40 steps!
    for p0 in range(1, 19):
        for p1 in range(19):
            for p2 in range(19):
                cur = (p0, p1, p2)
                while len(cur) > 1 and cur[-1] == 0:
                    cur = cur[:-1]
                seen = {}
                modes = []
                max_len = len(cur)
                for t in range(60):
                    if len(cur) > 18:
                        break
                    if cur in seen:
                        c0 = seen[cur]
                        cyc_m = "".join(modes[c0:])
                        if "G" in cyc_m:
                            b10_cycles.append(((p0, p1, p2), cur, cyc_m))
                        break
                    seen[cur] = t
                    cur, m = step_outer_zero_bulk(cur)
                    modes.append(m)
                    if len(cur) > max_len:
                        max_len = len(cur)
                else:
                    if len(cur) <= 18:
                        b10_slow_growth.append(((p0, p1, p2), len(cur), cur[:8]))

    # Deduplicate cycles
    uniq_b10 = sorted({(c, m) for _, c, m in b10_cycles})
    print(
        f"  Base-10 `A 0^infty` (len<=3, 6498 seeds): bounded G-cycles={len(uniq_b10)}, "
        f"len<=18 at t=60={len(b10_slow_growth)} ({time.perf_counter()-t0:.2f}s)",
        flush=True,
    )
    if uniq_b10:
        print(f"  !!! FOUND BASE-10 OUTER CYCLES: {uniq_b10[:10]} !!!", flush=True)
    if b10_slow_growth:
        print(f"  Slow-growth seeds: {b10_slow_growth[:6]}", flush=True)
    return {
        "b2_cycles_count": len(b2_cycles),
        "b2_sample": b2_cycles[:5],
        "b10_cycles": uniq_b10[:20],
        "b10_slow_growth_count": len(b10_slow_growth),
    }


def main() -> None:
    r1 = test_base2_control()
    r2 = analyze_base10_period1_bulk()
    r3 = search_base10_zero_bulk_outer_cycles()
    ev_dir = Path(__file__).resolve().parent.parent / "evidence"
    (ev_dir / "base10_sparse_invariants.json").write_text(
        json.dumps({"b2_control": r1, "b10_p1_bulk": r2, "b10_zero_bulk_outer": r3}, indent=2),
        encoding="utf-8",
    )
    print("\nSaved evidence/base10_sparse_invariants.json.", flush=True)


if __name__ == "__main__":
    main()
