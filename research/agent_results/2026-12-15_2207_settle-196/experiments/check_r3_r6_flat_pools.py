"""1. Compute exact parity-alternating `Flat.St` pool sizes for `R_{3, 2m} = (3, 3, ..., 3)` and
      `R_{6, 2m} = (6, 6, ..., 6)` (for direct Lean 4 formalization!).
2. Fast survey of ALL 90 2-periodic flat targets `Alt(a, b) = (a, b, a, b, ...)` (even width 2m,
   so half-word is `(a, b, a, b, ...)` of length m, or symmetric `(a, b, ..., b, a)`!) to see
   which close at all widths vs which spawn deep rays!
"""

from __future__ import annotations

from collections import deque
import json
from pathlib import Path
import time
from typing import Dict, List, Set, Tuple

from check_q2_flat_pool import Frame, St, flat_mid, flat_next
from odd_q_explorer import Machine, lift_exact, min_accepted_half_len, try_prefix_obstruction


def check_alt_flat_pool(label: str, q0: int, even_q: Tuple[int, ...], odd_q: Tuple[int, ...], max_k: int = 4) -> None:
    """Parity-tagged state (par in {0, 1}, St): after col 0 (par=0), next col has par=1, etc."""
    init_states = [(tuple((0, 0, 10) for _ in range(k)), 1) for k in range(max_k)]
    pool: Set[Tuple[int, St]] = set()
    frontier: Set[Tuple[int, St]] = set()
    for st in init_states:
        for nxt in flat_next(0, q0, st[1], st[0]):
            frontier.add((1, nxt))  # after col 0, next col index is 1 (odd)!
    while frontier:
        pool |= frontier
        nxt_f: Set[Tuple[int, St]] = set()
        for par, (frs, z) in frontier:
            q_set = even_q if par == 0 else odd_q
            for q in q_set:
                for nst in flat_next(1, q, z, frs):
                    nxt_f.add((1 - par, nst))
        frontier = nxt_f - pool
    # At center index m: if m is even (par=0), center sum must be in even_q; if m is odd (par=1), in odd_q!
    bad = []
    for par, (frs, z) in pool:
        mval = flat_mid(z, frs)
        q_set = even_q if par == 0 else odd_q
        if mval in q_set and (mval % 2 == 0):
            bad.append((par, frs, z, mval))
    print(f"  {label:14s}: parity_pool={len(pool):4d} | bad_center={len(bad)} (sample={bad[:3]})", flush=True)


def make_alt_even_machine(a: int, b: int) -> Machine:
    """Even-width symmetric target whose half-word is (a, b, a, b, ...) of ANY length >= 2!
    (So full row is a, b, a, b, ..., b, a or a, b, ..., a, a, ..., b, a.)
    """
    # State 0: read a -> state 1
    # State 1: read b -> state 2 (can accept even center -1 if m >= 2? Wait: at state 1 length=1 -> W=2 is (a, a);
    #          require m >= 2 so accept at state 2 AND state 3!)
    # State 2 (len 2, read a, b): read a -> state 3; accept {-1}
    # State 3 (len 3, read a, b, a): read b -> state 2; accept {-1}
    states = [
        ({a: frozenset({1})}, frozenset()),
        ({b: frozenset({2})}, frozenset()),
        ({a: frozenset({3})}, frozenset({-1})),
        ({b: frozenset({2})}, frozenset({-1})),
    ]
    return states, False


def quick_close(m: Machine, max_d: int = 8, max_st: int = 5000, t_bud: float = 1.5) -> Tuple[bool, int]:
    t0 = time.perf_counter()
    q: deque[Tuple[str, Machine]] = deque([("", m)])
    max_b = 0
    while q and (time.perf_counter() - t0) < t_bud:
        sc, cur = q.popleft()
        d = len(sc)
        if d >= 3:
            hl = min_accepted_half_len(cur)
            pk = try_prefix_obstruction(cur, max_L=min(6, hl), max_steps=4, word_cap=4000)
            if pk is not None and pk["all_widths_covered"]:
                max_b = max(max_b, d + int(pk["steps"]) - 1)
                continue
        if d >= max_d or len(cur[0]) > max_st:
            return False, -1
        for mode in ("G", "S"):
            try:
                cm = lift_exact(cur, mode, enforce_non_f=False, max_raw_states=80000)
            except MemoryError:
                return False, -1
            if cm is None:
                max_b = max(max_b, d)
            else:
                q.append((sc + mode, cm))
    if q:
        return False, -1
    return True, max_b


def main() -> None:
    print("=== 1. Exact Parity-Alternating `Flat.St` Pools for R_{3,even} and R_{6,even} ===", flush=True)
    # R_{3, even}: G-parent has outer = 12 (slow 12 = 3 => k < 4), even cols in {3, 12}, odd cols in {0, 9}!
    check_alt_flat_pool("R3_G_parent", 12, (3, 12), (0, 9), max_k=4)
    # R_{6, even}: G-parent has outer = 15 (slow 15 = 3 => k < 4), even cols in {6, 15}, odd cols in {0, 9}!
    check_alt_flat_pool("R6_G_parent", 15, (6, 15), (0, 9), max_k=4)

    print("\n=== 2. Fast All-Width Closure Survey of ALL 90 2-Periodic Targets Alt(a, b) (even W >= 4) ===", flush=True)
    closed_pairs = {}
    open_pairs = []
    t0 = time.perf_counter()
    for a in range(1, 10):
        for b in range(0, 10):
            m = make_alt_even_machine(a, b)
            ok, bnd = quick_close(m, max_d=8, max_st=5000, t_bud=1.2)
            if ok:
                closed_pairs[f"({a},{b})"] = bnd
            else:
                open_pairs.append((a, b))
    print(f"  Closed {len(closed_pairs)} / 90 2-periodic Alt(a, b) targets at ALL WIDTHS in {time.perf_counter()-t0:.1f}s!", flush=True)
    print(f"  Closed sample (bound <= 4): {[(k, v) for k, v in closed_pairs.items() if v <= 4][:20]}", flush=True)
    print(f"  Closed count by bound: { {b: sum(1 for v in closed_pairs.values() if v == b) for b in sorted(set(closed_pairs.values()))} }", flush=True)
    print(f"  Open ({len(open_pairs)}): {open_pairs}", flush=True)

    ev_dir = Path(__file__).resolve().parent.parent / "evidence"
    (ev_dir / "alt_2periodic_survey.json").write_text(
        json.dumps({"closed_count": len(closed_pairs), "closed": closed_pairs, "open": open_pairs}, indent=2),
        encoding="utf-8",
    )
    print("Saved evidence/alt_2periodic_survey.json.", flush=True)


if __name__ == "__main__":
    main()
