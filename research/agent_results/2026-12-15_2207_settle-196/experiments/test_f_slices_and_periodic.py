"""Survey of:
1. Exact 9-part partition F = union_{a=1..9} F^(a) (where p_0 = a) through depth 6-8:
   which schedules survive per leading folded sum a, and are there ANY new exact-center exclusions?
2. Exponentially large F-slices:
   - F_{<=1} (binary folded sums {0,1}, size 2^{H-1})
   - F_{<=2} ({0,1,2}, size 2*3^{H-1})
   - F_even_digits ({0,2,4,6,8}, size 4*5^{H-1})
   - F_odd_digits ({1,3,5,7,9}, size 5^H)
   - F_{>=5} ({5,6,7,8,9}, size 5^H)
   - F_{0,9} ({0,9}, size 2^{H-1})
   Compute exact surviving schedules through depth 6 AND test whether any exponentially large
   F-slice closes at ALL WIDTHS!
3. All 1-periodic constant-row targets R_r = (r, r, ..., r) for r = 1..9 (both even and odd)!
"""

from __future__ import annotations

from collections import deque
import json
from pathlib import Path
import time
from typing import Dict, FrozenSet, List, Optional, Sequence, Tuple

from odd_q_explorer import (
    Machine,
    lift_exact,
    min_accepted_half_len,
    try_prefix_obstruction,
)


def make_alphabet_f_machine(
    first_syms: Sequence[int],
    interior_syms: Sequence[int],
    center_syms: Sequence[int],
    is_odd: bool,
) -> Machine:
    """2-state machine accepting all rows with p_0 in first_syms, p_i in interior_syms,
    and center in center_syms (for odd) or {-1} (for even)."""
    adj0 = {u: frozenset({1}) for u in first_syms}
    adj1 = {u: frozenset({1}) for u in interior_syms}
    if is_odd:
        acc0 = frozenset(c for c in center_syms if c in first_syms)
        acc1 = frozenset(center_syms)
    else:
        acc0 = frozenset()
        acc1 = frozenset({-1})
    return ([(adj0, acc0), (adj1, acc1)], is_odd)


def close_target_tree(
    name: str,
    root: Machine,
    max_depth: int = 10,
    max_states: int = 15000,
    time_budget_s: float = 12.0,
    try_prefix: bool = True,
) -> Dict[str, object]:
    t0 = time.perf_counter()
    q: deque[Tuple[str, Machine]] = deque([("", root)])
    closed_leaves = []
    open_leaves = []
    max_bound = 0
    expanded = 0
    surviving_by_d: Dict[int, int] = {}

    while q and (time.perf_counter() - t0) < time_budget_s:
        sc, m = q.popleft()
        d = len(sc)
        surviving_by_d[d] = surviving_by_d.get(d, 0) + 1
        n_st = len(m[0])
        hl = min_accepted_half_len(m)

        if try_prefix and d >= 3:
            pk = try_prefix_obstruction(m, max_L=min(8, hl), max_steps=6, word_cap=12000)
            if pk is not None and pk["all_widths_covered"]:
                b = d + int(pk["steps"]) - 1
                max_bound = max(max_bound, b)
                closed_leaves.append({"sched": sc, "type": "PREFIX", "L": pk["L"], "steps": pk["steps"], "bound": b})
                continue

        if d >= max_depth or n_st > max_states:
            open_leaves.append({"sched": sc, "states": n_st, "min_hl": hl})
            continue

        expanded += 1
        for mode in ("G", "S"):
            nsc = sc + mode
            try:
                cm = lift_exact(m, mode, enforce_non_f=False, max_raw_states=250000)
            except MemoryError:
                open_leaves.append({"sched": nsc, "states": -1, "min_hl": -1})
                continue
            if cm is None:
                max_bound = max(max_bound, d)
                closed_leaves.append({"sched": nsc, "type": "EMPTY", "bound": d})
            else:
                q.append((nsc, cm))

    while q:
        sc, m = q.popleft()
        open_leaves.append({"sched": sc, "states": len(m[0]), "min_hl": min_accepted_half_len(m)})

    closed = len(open_leaves) == 0
    kraft_ok = False
    if closed and closed_leaves:
        ml = max(len(x["sched"]) for x in closed_leaves)
        mass = sum(1 << (ml - len(x["sched"])) for x in closed_leaves)
        kraft_ok = (mass == (1 << ml))

    print(
        f"  {name:20s}: CLOSED={str(closed):5s} Kraft={str(kraft_ok):5s} bound={str(max_bound if closed else None):4s} "
        f"exp={expanded:3d} cl={len(closed_leaves):3d} op={len(open_leaves):3d} "
        f"open_sample={[x['sched'] for x in open_leaves[:4]]} ({time.perf_counter()-t0:.2f}s)",
        flush=True,
    )
    return {
        "name": name,
        "closed": closed,
        "kraft": kraft_ok,
        "bound": max_bound if closed else None,
        "expanded": expanded,
        "closed_leaves_count": len(closed_leaves),
        "open_leaves_count": len(open_leaves),
        "open_sample": open_leaves[:6],
        "surviving_by_d": surviving_by_d,
        "elapsed_s": round(time.perf_counter() - t0, 2),
    }


def main() -> None:
    results: Dict[str, object] = {"constant_rows": {}, "exp_slices": {}, "f_partition_p0": {}}

    print("=== 1. Constant-Row Flat Targets R_r = (r, r, ..., r) for r = 1..9 ===", flush=True)
    for r in range(1, 10):
        for is_odd in (False, True):
            if is_odd and (r % 2 == 1):
                # Odd center sum must be even (2*d_c), so (r,...,r) with odd r is impossible for odd W!
                continue
            tag = f"R_{r}_{'odd' if is_odd else 'even'}"
            m = make_alphabet_f_machine([r], [r], [r] if is_odd else [], is_odd)
            results["constant_rows"][tag] = close_target_tree(tag, m, max_depth=10, max_states=15000, time_budget_s=10.0)

    print("\n=== 2. Exponentially Large F-Slices (size c^{W/2}!) ===", flush=True)
    slices = [
        ("F_le1_even", [1], [0, 1], [], False),
        ("F_le1_odd", [1], [0, 1], [0], True),
        ("F_le2_even", [1, 2], [0, 1, 2], [], False),
        ("F_le2_odd", [1, 2], [0, 1, 2], [0, 2], True),
        ("F_even_syms_even", [2, 4, 6, 8], [0, 2, 4, 6, 8], [], False),
        ("F_even_syms_odd", [2, 4, 6, 8], [0, 2, 4, 6, 8], [0, 2, 4, 6, 8], True),
        ("F_odd_syms_even", [1, 3, 5, 7, 9], [1, 3, 5, 7, 9], [], False),
        ("F_0_and_9_even", [9], [0, 9], [], False),
        ("F_0_and_9_odd", [9], [0, 9], [0], True),
        ("F_1_and_2_even", [1, 2], [1, 2], [], False),
        ("F_1_and_2_odd", [1, 2], [1, 2], [2], True),
        ("F_ge5_even", [5, 6, 7, 8, 9], [5, 6, 7, 8, 9], [], False),
    ]
    for name, fs, ins, cs, is_odd in slices:
        m = make_alphabet_f_machine(fs, ins, cs, is_odd)
        results["exp_slices"][name] = close_target_tree(name, m, max_depth=8, max_states=10000, time_budget_s=8.0)

    print("\n=== 3. Exact 9-Part Partition F = union_{a=1..9} F^(a) (depth <= 6, exact-center) ===", flush=True)
    for a in range(1, 10):
        for is_odd in (False, True):
            tag = f"F_p0={a}_{'odd' if is_odd else 'even'}"
            m = make_alphabet_f_machine([a], list(range(10)), [0, 2, 4, 6, 8], is_odd)
            results["f_partition_p0"][tag] = close_target_tree(
                tag, m, max_depth=6, max_states=15000, time_budget_s=6.0, try_prefix=False
            )

    ev_dir = Path(__file__).resolve().parent.parent / "evidence"
    (ev_dir / "f_slices_and_periodic.json").write_text(json.dumps(results, indent=2), encoding="utf-8")
    print("\nSaved evidence/f_slices_and_periodic.json.", flush=True)


if __name__ == "__main__":
    main()
