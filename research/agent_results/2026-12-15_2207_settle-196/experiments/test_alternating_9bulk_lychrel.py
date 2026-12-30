"""EXACT Alternating-Carry `(b-1)^k` Bulk Self-Reproducing Lychrel Template Search!

Why this is the exact mathematical model of ALL classic proven Lychrel bases (2, 4, 11, 17, 20, 26):
  On a folded bulk of `(b-1)^k` (i.e. `1^k` in base 2, `9^k` in base 10, `10^k` in base 11):
  BOTH carry configurations `(e_bulk=1, a_bulk=0)` and `(e_bulk=0, a_bulk=1)` preserve `(b-1)^k`!
  Specifically, for an outer prefix `A` followed by `(b-1)^infty` with incoming high carry `e_in in {0, 1}`:
    - Low carries start at `a_0 = 0`, sweep left-to-right across `A` and settle to some `a_out in {0, 1}`!
      (If `a_out == 0`, low digits in bulk are `b-1`; if `a_out == 1`, low digits in bulk are `0`!)
    - High carries start at `e_in in {0, 1}` from the center, sweep right-to-left across `(b-1)^infty` and `A`!
      (If `e_in == 1`, high digits in bulk are `0`; if `e_in == 0`, high digits in bulk are `b-1`!)
    - Therefore, `(b-1)^k` is PRESERVED as `(b-1)^{k'}` IFF **`a_out + e_in == 1`** (i.e. `e_in == 1 - a_out`)!!
      - WAIT A SECOND!! Notice `a_out` depends ONLY on `A` (NOT on `e_in`!!)!
      - So for ANY outer prefix `A` on `(b-1)^infty`, there is a **UNIQUE** compatible `e_in = 1 - a_out(A)` that
        preserves the `(b-1)^k` bulk!!
      - THAT MEANS `A -> A'` IS A **100% DETERMINISTIC MAP** ON FINITE OUTER PREFIXES `A`!!

  AND SIMILARLY for the CENTER `(b-1)^infty C`:
    - For a given incoming low carry `a_in in {0, 1}` from the outer end, high carries sweep right-to-left
      from the center and settle to some `e_out in {0, 1}`!
    - For `(A, C)` to couple cleanly across `(b-1)^k`, we just need at EVERY step `t` of the joint cycle:
      `a_out(A_t) + e_out(C_t) == 1` (so the bulk `(b-1)^k` stays `(b-1)^{k'}` forever!),
      AND `net_G_steps_in_cycle > 0`, AND `A_t, C_t` never simultaneously enter `F`!

Let's verify this IMMEDIATELY on Base 2 (`10110`), Base 4, and Base 11 (`77`), and then run an
EXHAUSTIVE search in Base 10!
"""

from __future__ import annotations

import json
from pathlib import Path
import time
from typing import Dict, List, Optional, Tuple


def step_outer_bminus1(A: Tuple[int, ...], base: int) -> Tuple[Tuple[int, ...], str, int, int]:
    """Exact deterministic evolution of outer prefix `A` on `(b-1)^infty` with unique bulk-preserving `e_in = 1 - a_out`!
    Returns (next_A, mode in {'G','S'}, a_out, e_in).
    """
    bm1 = base - 1
    W = list(A) + [bm1, bm1]
    L = len(W)

    # 1. Left-to-right low carries depend ONLY on A!
    a = [0] * (L + 1)
    l = [0] * L
    for i in range(L):
        a[i + 1], l[i] = divmod(W[i] + a[i], base)
    # Note: on bm1, (bm1 + 0)//b = 0 and (bm1 + 1)//b = 1, so a[i] is ALREADY constant across trailing bm1's!
    a_out = a[L]
    # Unique bulk-preserving incoming high carry!
    e_in = 1 - a_out

    # 2. Right-to-left high carries from e_L = e_in
    e = [0] * (L + 1)
    e[L] = e_in
    z = [0] * L
    for i in range(L - 1, -1, -1):
        e[i], z[i] = divmod(W[i] + e[i + 1], base)

    if e[0] == 1:
        q = [1 + l[0]] + [z[i - 1] + l[i] for i in range(1, L)]
        mode = "G"
    else:
        q = [z[i] + l[i] for i in range(L)]
        mode = "S"

    # Verify bulk preserved at right end!
    assert q[-1] == bm1, f"Bulk not preserved: q={q}, bm1={bm1}"
    while len(q) > 1 and q[-1] == bm1:
        q.pop()
    return tuple(q), mode, a_out, e_in


def search_alternating_outer(base: int, max_init_len: int, max_len: int = 18, max_steps: int = 120) -> Dict[str, object]:
    t0 = time.perf_counter()
    bm1 = base - 1
    max_sym = 2 * bm1
    cycles: Dict[Tuple[Tuple[int, ...], ...], Tuple[str, str]] = {}
    slow = []

    def trace_seed(seed: Tuple[int, ...]) -> None:
        cur = seed
        while len(cur) > 1 and cur[-1] == bm1:
            cur = cur[:-1]
        seen: Dict[Tuple[int, ...], int] = {}
        hist: List[Tuple[int, ...]] = []
        modes: List[str] = []
        a_seq: List[str] = []
        for t in range(max_steps):
            if len(cur) > max_len:
                return
            if cur in seen:
                c0 = seen[cur]
                c_st = hist[c0:]
                c_m = "".join(modes[c0:])
                c_a = "".join(a_seq[c0:])
                if "G" in c_m:
                    rots = [
                        (tuple(c_st[i:] + c_st[:i]), c_m[i:] + c_m[:i], c_a[i:] + c_a[:i])
                        for i in range(len(c_st))
                    ]
                    bs, bm, ba = min(rots)
                    cycles[bs] = (bm, ba)
                return
            seen[cur] = t
            hist.append(cur)
            nxt, m, a_out, _ = step_outer_bminus1(cur, base)
            modes.append(m)
            a_seq.append(str(a_out))
            cur = nxt
        if len(cur) <= max_len:
            slow.append((seed, len(cur), cur[:8]))

    def dfs(pref: List[int]) -> None:
        if pref:
            trace_seed(tuple(pref))
        if len(pref) == max_init_len:
            return
        lo = 1 if not pref else 0
        for s in range(lo, max_sym + 1):
            pref.append(s)
            dfs(pref)
            pref.pop()

    dfs([])
    cyc_list = [
        {"period": len(k), "modes": v[0], "a_out_seq": v[1], "states": [list(x) for x in k]}
        for k, v in sorted(cycles.items(), key=lambda kv: (len(kv[0]), kv[0]))
    ]
    print(
        f"  base={base:2d} (bulk={bm1:2d}, initL<={max_init_len}): G-cycles={len(cyc_list)} slow={len(slow)} ({time.perf_counter()-t0:.2f}s)",
        flush=True,
    )
    for c in cyc_list[:10]:
        print(f"    CYCLE p={c['period']:2d} modes={c['modes']} a_out={c['a_out_seq']} states={c['states']}", flush=True)
    return {"base": base, "cycles": cyc_list, "slow_count": len(slow)}


def main() -> None:
    print("=== Alternating-Carry `(b-1)^k` Outer Cycle Search (Positive Controls: Base 2, 4, 11 -> Base 10!) ===", flush=True)
    res = {}
    res["base2_L4"] = search_alternating_outer(2, max_init_len=4)
    res["base4_L3"] = search_alternating_outer(4, max_init_len=3)
    res["base11_L2"] = search_alternating_outer(11, max_init_len=2)
    res["base10_L3"] = search_alternating_outer(10, max_init_len=3)
    res["base10_L4"] = search_alternating_outer(10, max_init_len=4, max_len=20, max_steps=100)

    ev_dir = Path(__file__).resolve().parent.parent / "evidence"
    (ev_dir / "alternating_9bulk_cycles.json").write_text(json.dumps(res, indent=2), encoding="utf-8")
    print("\nSaved evidence/alternating_9bulk_cycles.json.", flush=True)


if __name__ == "__main__":
    main()
