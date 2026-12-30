"""Push the 15 open even-width 2-periodic `Alt(a, b)` targets AND sweep ALL odd-width 2-periodic
`Alt_odd(a, b)` targets with exact Kraft=1 verification!
"""

from __future__ import annotations

from collections import deque
import json
from pathlib import Path
import time
from typing import Dict, List, Tuple

from check_r3_r6_flat_pools import make_alt_even_machine
from odd_q_explorer import Machine, lift_exact, min_accepted_half_len, try_prefix_obstruction


def make_alt_odd_machine(a: int, b: int) -> Machine:
    """Odd-width symmetric target whose half-word is (a, b, a, b, ...) of length >= 2,
    with center equal to the NEXT alternating symbol (`a` if even half-length, `b` if odd half-length)
    provided that center symbol is EVEN (since center = 2 * d_c must be even)!
    """
    acc2 = frozenset({a}) if (a % 2 == 0) else frozenset()
    acc3 = frozenset({b}) if (b % 2 == 0) else frozenset()
    states = [
        ({a: frozenset({1})}, frozenset()),
        ({b: frozenset({2})}, frozenset()),
        ({a: frozenset({3})}, acc2),
        ({b: frozenset({2})}, acc3),
    ]
    return states, True


def certify_close(m: Machine, max_d: int = 12, max_st: int = 20000, t_bud: float = 6.0) -> Tuple[bool, int, int]:
    t0 = time.perf_counter()
    # Quick emptiness check (e.g. if both a and b are odd for odd-width!)
    if not any(fin for _, fin in m[0]):
        return True, -1, 0
    q: deque[Tuple[str, Machine]] = deque([("", m)])
    leaves: List[str] = []
    max_b = 0
    while q and (time.perf_counter() - t0) < t_bud:
        sc, cur = q.popleft()
        d = len(sc)
        if d >= 3:
            hl = min_accepted_half_len(cur)
            pk = try_prefix_obstruction(cur, max_L=min(8, hl), max_steps=6, word_cap=12000)
            if pk is not None and pk["all_widths_covered"]:
                max_b = max(max_b, d + int(pk["steps"]) - 1)
                leaves.append(sc)
                continue
        if d >= max_d or len(cur[0]) > max_st:
            return False, -1, len(leaves)
        for mode in ("G", "S"):
            try:
                cm = lift_exact(cur, mode, enforce_non_f=False, max_raw_states=200000)
            except MemoryError:
                return False, -1, len(leaves)
            if cm is None:
                max_b = max(max_b, d)
                leaves.append(sc + mode)
            else:
                q.append((sc + mode, cm))
    if q:
        return False, -1, len(leaves)
    ml = max(len(s) for s in leaves)
    assert sum(1 << (ml - len(s)) for s in leaves) == (1 << ml), "Kraft mismatch!"
    return True, max_b, len(leaves)


def main() -> None:
    print("=== 1. Pushing the 15 Previously Open Even Alt(a, b) Targets ===", flush=True)
    open15 = [(1, 1), (2, 2), (2, 3), (3, 6), (4, 4), (4, 5), (4, 6), (4, 8), (4, 9), (5, 7), (6, 9), (8, 8), (8, 9), (9, 4), (9, 9)]
    newly_closed = {}
    still_open = []
    for a, b in open15:
        ok, bnd, nl = certify_close(make_alt_even_machine(a, b), max_d=12, max_st=25000, t_bud=6.0)
        if ok:
            newly_closed[f"({a},{b})"] = {"bound": bnd, "leaves": nl}
            print(f"  Alt_even({a},{b}): NEWLY CLOSED ALL WIDTHS (Kraft=1, bound <= {bnd}, {nl} leaves)!", flush=True)
        else:
            still_open.append((a, b))
            print(f"  Alt_even({a},{b}): STILL OPEN", flush=True)
    print(f"  Total Even Alt(a, b) closed: {75 + len(newly_closed)} / 90! Still open ({len(still_open)}): {still_open}", flush=True)

    print("\n=== 2. Complete Survey of ALL 90 Odd-Width Alt_odd(a, b) Targets ===", flush=True)
    odd_imposs = 0
    odd_closed = {}
    odd_open = []
    t0 = time.perf_counter()
    for a in range(1, 10):
        for b in range(0, 10):
            if (a % 2 == 1) and (b % 2 == 1):
                odd_imposs += 1
                continue
            ok, bnd, nl = certify_close(make_alt_odd_machine(a, b), max_d=10, max_st=12000, t_bud=1.5)
            if ok:
                odd_closed[f"({a},{b})"] = {"bound": bnd, "leaves": nl}
            else:
                odd_open.append((a, b))
    print(
        f"  Odd Alt(a, b): {odd_imposs} impossible (both odd) + {len(odd_closed)} Kraft=1 CLOSED ALL WIDTHS = "
        f"{odd_imposs + len(odd_closed)} / 90 closed in {time.perf_counter()-t0:.1f}s!",
        flush=True,
    )
    print(f"  Odd Alt still open ({len(odd_open)}): {odd_open}", flush=True)

    ev_dir = Path(__file__).resolve().parent.parent / "evidence"
    (ev_dir / "alt_2periodic_complete.json").write_text(
        json.dumps({
            "even_total_closed": 75 + len(newly_closed),
            "even_newly_closed": newly_closed,
            "even_still_open": still_open,
            "odd_impossible_both_odd": odd_imposs,
            "odd_closed_count": len(odd_closed),
            "odd_closed": odd_closed,
            "odd_still_open": odd_open,
        }, indent=2),
        encoding="utf-8",
    )
    print("Saved evidence/alt_2periodic_complete.json.", flush=True)


if __name__ == "__main__":
    main()
