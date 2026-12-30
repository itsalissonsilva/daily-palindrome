"""EXACT Base-2 (control) & Base-10 search for `A (b-1)^k C` (9^k bulk!) and `A (2b-2)^k C` (18^k bulk!)
self-reproducing Lychrel templates!

Mathematical key:
  For ANY base b >= 2, the constant folded bulk `u = b - 1` (i.e. `1` in base 2, `9` in base 10)
  with asymmetric carry `(a_low = 0, e_high = 1)` is an EXACT FIXED POINT of BOTH `S` and `G` steps:
    - Low half:  (b-1) + 0 = b-1 => l = b-1, carry_out = 0 (= a_low)
    - High half: (b-1) + 1 = b   => z = 0,   carry_out = 1 (= e_high)
    - Under S:   q = l + z = (b-1) + 0 = b-1
    - Under G:   h = z = 0, q = l + h = (b-1) + 0 = b-1!
  Similarly, `(a_low = 1, e_high = 0)` on `u = b-1` is ALSO an exact fixed point of both S and G!
  And `u = 2(b-1)` (`18` in base 10) with `(a_low = 1, e_high = 1)` is an exact fixed point of both S and G!

  Therefore, on `A (b-1)^infty` with right-incoming carry `e_L = 1` (the exact setting of base-2 `10110`!),
  the outer prefix `A` evolves DETERMINISTICALLY!
  Let's test:
    1. Base 2 `A 1^infty` (with e_L = 1 and e_L = 0): MUST immediately recover `10110`'s cycle `(1, 0)`!
    2. Base 10 `A 9^infty` (with e_L = 1 and e_L = 0) AND `A 18^infty` (e_L = 1):
       Exhaustive search over ALL outer prefixes A of length L = 1..4 (trimmed of trailing bulk symbol!)
       for ANY bounded-length cycle with >= 1 `G` step!!
    3. ALSO test the CENTER `9^infty C` (with left-incoming carry `a_0 = 0` and `a_0 = 1`) in Base 2 and Base 10!
"""

from __future__ import annotations

import json
from pathlib import Path
import time
from typing import Dict, List, Tuple


def step_outer_bulk(A: Tuple[int, ...], base: int, bulk: int, e_bulk: int, a_bulk: int) -> Tuple[Tuple[int, ...], str]:
    """Exact deterministic one-step evolution of outer prefix `A` followed by `bulk^infty`
    (with right-incoming high carry e_bulk and bulk low carry a_bulk).
    """
    # Pad one extra bulk symbol on right so any carry into/out of A settles cleanly
    # Actually pad 2 bulk symbols, compute, then strip trailing `bulk`s!
    W = list(A) + [bulk, bulk]
    L = len(W)
    e = [0] * (L + 1)
    e[L] = e_bulk
    z = [0] * L
    for i in range(L - 1, -1, -1):
        e[i], z[i] = divmod(W[i] + e[i + 1], base)
    a = [0] * (L + 1)
    a[0] = 0
    l = [0] * L
    for i in range(L):
        a[i + 1], l[i] = divmod(W[i] + a[i], base)
    # Check low carry into bulk settled to a_bulk? Wait: if A emits a_L != a_bulk,
    # it propagates into the `bulk^infty` region! Pad dynamically until a[i] == a_bulk!
    while a[L] != a_bulk:
        W.append(bulk)
        L += 1
        e = [0] * (L + 1)
        e[L] = e_bulk
        z = [0] * L
        for i in range(L - 1, -1, -1):
            e[i], z[i] = divmod(W[i] + e[i + 1], base)
        a = [0] * (L + 1)
        l = [0] * L
        for i in range(L):
            a[i + 1], l[i] = divmod(W[i] + a[i], base)
        if L > 40:
            return tuple(W[:25]), "OVERFLOW"

    if e[0] == 1:
        # Growth! Output q_0 = 1 + l_0, q_i = z_{i-1} + l_i
        q = [1 + l[0]] + [z[i - 1] + l[i] for i in range(1, L)]
        mode = "G"
    else:
        q = [z[i] + l[i] for i in range(L)]
        mode = "S"

    # Trim trailing `bulk` symbols (leaving at least length 1)
    while len(q) > 1 and q[-1] == bulk:
        q.pop()
    return tuple(q), mode


def search_outer_cycles(
    base: int, bulk: int, e_bulk: int, a_bulk: int, max_init_len: int, max_len: int = 16, max_steps: int = 80
) -> Dict[str, object]:
    t0 = time.perf_counter()
    max_sym = 2 * (base - 1)
    cycles: Dict[Tuple[Tuple[int, ...], ...], str] = {}
    slow_count = 0

    def dfs_seeds(prefix: List[int]) -> None:
        nonlocal slow_count
        if prefix:
            cur = tuple(prefix)
            while len(cur) > 1 and cur[-1] == bulk:
                cur = cur[:-1]
            seen: Dict[Tuple[int, ...], int] = {}
            hist: List[Tuple[int, ...]] = []
            modes: List[str] = []
            for t in range(max_steps):
                if len(cur) > max_len:
                    break
                if cur in seen:
                    c0 = seen[cur]
                    cyc_states = hist[c0:]
                    cyc_modes = "".join(modes[c0:])
                    if "G" in cyc_modes:
                        # Canonicalize rotation
                        rots = [(tuple(cyc_states[i:] + cyc_states[:i]), cyc_modes[i:] + cyc_modes[:i]) for i in range(len(cyc_states))]
                        best_s, best_m = min(rots)
                        cycles[best_s] = best_m
                    break
                seen[cur] = t
                hist.append(cur)
                nxt, m = step_outer_bulk(cur, base, bulk, e_bulk, a_bulk)
                if m == "OVERFLOW":
                    break
                modes.append(m)
                cur = nxt
            else:
                if len(cur) <= max_len:
                    slow_count += 1
        if len(prefix) == max_init_len:
            return
        lo = 1 if not prefix else 0
        for s in range(lo, max_sym + 1):
            prefix.append(s)
            dfs_seeds(prefix)
            prefix.pop()

    dfs_seeds([])
    cyc_list = [{"period": len(k), "modes": v, "states": [list(x) for x in k]} for k, v in sorted(cycles.items())]
    print(
        f"  base={base:2d} bulk={bulk:2d} (e={e_bulk},a={a_bulk}) initL<={max_init_len}: "
        f"G-cycles={len(cyc_list)} slow={slow_count} ({time.perf_counter()-t0:.2f}s)",
        flush=True,
    )
    for c in cyc_list[:6]:
        print(f"    CYCLE p={c['period']} modes={c['modes']} states={c['states']}", flush=True)
    return {"base": base, "bulk": bulk, "e_bulk": e_bulk, "a_bulk": a_bulk, "cycles": cyc_list, "slow_count": slow_count}


def main() -> None:
    print("=== Self-Reproducing Outer Boundary Cycles on Fixed Bulks (Base 2 Control -> Base 10) ===", flush=True)
    res = {}
    # Base 2 positive control!
    res["b2_bulk1_e1_a0"] = search_outer_cycles(2, 1, 1, 0, max_init_len=4)
    res["b2_bulk1_e0_a1"] = search_outer_cycles(2, 1, 0, 1, max_init_len=4)
    res["b2_bulk2_e1_a1"] = search_outer_cycles(2, 2, 1, 1, max_init_len=4)

    # Base 11 positive control (known Lychrel base! e.g. 77 in base 11 -> check bulk 10!)
    res["b11_bulk10_e1_a0"] = search_outer_cycles(11, 10, 1, 0, max_init_len=2)

    # Base 10 exhaustive tests!
    res["b10_bulk9_e1_a0_L3"] = search_outer_cycles(10, 9, 1, 0, max_init_len=3)
    res["b10_bulk9_e0_a1_L3"] = search_outer_cycles(10, 9, 0, 1, max_init_len=3)
    res["b10_bulk18_e1_a1_L3"] = search_outer_cycles(10, 18, 1, 1, max_init_len=3)

    # Also test Base 4 (known Lychrel base: bulk 3!) and Base 17 (bulk 16!) as cross-base calibration!
    res["b4_bulk3_e1_a0"] = search_outer_cycles(4, 3, 1, 0, max_init_len=3)

    ev_dir = Path(__file__).resolve().parent.parent / "evidence"
    (ev_dir / "base10_9bulk_invariants.json").write_text(json.dumps(res, indent=2), encoding="utf-8")
    print("\nSaved evidence/base10_9bulk_invariants.json.", flush=True)


if __name__ == "__main__":
    main()
