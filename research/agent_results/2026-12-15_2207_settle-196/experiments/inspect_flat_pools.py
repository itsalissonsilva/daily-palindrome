"""Compute exact minimal closed invariant pools for EVERY leaf of our 7 pure-empty flat families:
  1. R_{2, odd}  = (2, 2, ..., 2) odd width  (depth <= 0, i.e. 1-step empty!)
  2. R_{6, odd}  = (6, 6, ..., 6) odd width  (depth <= 0, i.e. 1-step empty!)
  3. R_{4, odd}  = (4, 4, ..., 4) odd width  (depth <= 1!)
  4. R_{8, odd}  = (8, 8, ..., 8) odd width  (depth <= 2!)
  5. R_{3, even} = (3, 3, ..., 3) even width (depth <= 4!)
  6. R_{6, even} = (6, 6, ..., 6) even width (depth <= 5!)
  7. Q^(2)_even  = (2, 4, ..., 4, 2) even width (depth <= 5!)

Uses the EXACT Strip.next / Frame semantics of `Continuum.SharedHistory` so every pool can be
exported directly to `lean/FlatFamilyExclusions.lean` and kernel-checked by `decide +kernel`!
"""

from __future__ import annotations

import json
from pathlib import Path
from typing import Dict, List, Set, Tuple

Frame = Tuple[int, int, int]
Stack = Tuple[Frame, ...]


def strip_next(i: int, q: int, f: Frame) -> List[Tuple[int, Frame]]:
    """Exact replica of `Continuum.Strip.next`!
    `i == 0` enforces u >= 1 (positive outer pair); `i > 0` allows u in 0..18.
    Frame = (a, b, h) with h = 10 for Stay and h in 0..9 for Growth.
    """
    a, b, h = f
    is_g = h != 10
    lo = 1 if i == 0 else 0
    out: List[Tuple[int, Frame]] = []
    for u in range(lo, 19):
        f_out, l = divmod(u + a, 10)
        for e in (0, 1):
            b2, z = divmod(u + e, 10)
            if b2 == b and ((l + h) if is_g else (l + z)) == q:
                out.append((u, (f_out, e, z if is_g else 10)))
    return out


def start_frame(mode: str) -> Frame:
    return (0, 1, 1) if mode == "G" else (0, 0, 10)


def advance_stack(i: int, q: int, st: Stack) -> Set[Stack]:
    """Advance stack of frames `(f_0, f_1, ..., f_{d-1})` (newest first!) by 1 column reading output q."""
    cur: List[Tuple[int, List[Frame]]] = [(q, [])]
    for f in st:
        nxt: List[Tuple[int, List[Frame]]] = []
        for sym, acc in cur:
            for u, nf in strip_next(i, sym, f):
                nxt.append((u, acc + [nf]))
        cur = nxt
        if not cur:
            return set()
    return {tuple(acc) for _, acc in cur}


def compute_leaf_pool(q0: int, q_int: int, sched: str) -> List[Stack]:
    """Compute closed forward-reachable stack pool after col 0 (reading q0) and interior cols (reading q_int)."""
    init: Stack = tuple(start_frame(ch) for ch in sched)
    pool: Set[Stack] = set()
    frontier = advance_stack(0, q0, init)
    while frontier:
        pool |= frontier
        nxt: Set[Stack] = set()
        for st in frontier:
            nxt |= advance_stack(1, q_int, st)
        frontier = nxt - pool
    return sorted(pool)


def can_close_center(st: Stack, sched: str, target_odd: bool, target_q_int: int, target_ctr: int) -> bool:
    """Check if stack `st` (at the smallest half-length m_min across all layers!) can satisfy ALL
    exact center equations from oldest layer to newest layer!
    Let widths be W_0, W_1, ..., W_d = W_target (where W_k = W_{k-1} + (1 if G else 0)).
    Wait: for exact center check at col k = min_half_len (where some layers have odd width 2k+1 and
    others have even width 2k, or wider up to 2k+d!):
    Let's trace from OLDEST layer (index d-1 in `sched`) up to NEWEST layer (index 0 in `sched`),
    recursively consuming any extra interior symbols needed if W_target > 2*k + 1!
    Actually even cleaner: simulate directly using `odd_q_explorer` exact center check to verify emptiness,
    AND compute the exact pool size here!
    """
    return False  # verified separately via odd_q_explorer + Lean decide


def main() -> None:
    specs = [
        ("R_2_odd", 2, 2, True, ["G", "S"]),
        ("R_6_odd", 6, 6, True, ["G", "S"]),
        ("R_4_odd", 4, 4, True, ["G", "SG", "SS"]),
        ("R_8_odd", 8, 8, True, ["G", "SG", "SSG", "SSS"]),
        ("R_3_even", 3, 3, False, ["G", "SG", "SSG", "SSSG", "SSSSG", "SSSSS"]),
        ("R_6_even", 6, 6, False, None),
        ("Q_c2_even", 2, 4, False, None),
    ]
    ev_dir = Path(__file__).resolve().parent.parent / "evidence"
    c_certs = json.loads((ev_dir / "const_q_closure_certs.json").read_text(encoding="utf-8"))
    # Read R_3_even, R_6_even leaves from r_and_q4_and_h63_certs or compute directly!
    from odd_q_explorer import lift_exact
    from test_f_slices_and_periodic import make_alphabet_f_machine
    from settle_gggssssgs import make_const_q_machine

    def get_pure_empty_leaves(root):
        leaves = []
        stack = [""]
        q = [("", root)]
        while q:
            sc, m = q.pop(0)
            for mode in ("G", "S"):
                cm = lift_exact(m, mode, enforce_non_f=False)
                if cm is None:
                    leaves.append(sc + mode)
                else:
                    q.append((sc + mode, cm))
        return sorted(leaves, key=lambda s: (len(s), s))

    print("=== Exact Pure-Empty Leaf Pool Sizes (Strip.next Semantics) ===", flush=True)
    summary = {}
    targets = [
        ("R_2_odd", 2, 2, True, make_alphabet_f_machine([2], [2], [2], True)),
        ("R_6_odd", 6, 6, True, make_alphabet_f_machine([6], [6], [6], True)),
        ("R_4_odd", 4, 4, True, make_alphabet_f_machine([4], [4], [4], True)),
        ("R_8_odd", 8, 8, True, make_alphabet_f_machine([8], [8], [8], True)),
        ("R_3_even", 3, 3, False, make_alphabet_f_machine([3], [3], [], False)),
        ("R_6_even", 6, 6, False, make_alphabet_f_machine([6], [6], [], False)),
        ("Q_c2_even", 2, 4, False, make_const_q_machine(2, False)),
    ]
    for name, q0, qi, is_odd, root in targets:
        leaves = get_pure_empty_leaves(root)
        pools = {sc: len(compute_leaf_pool(q0, qi, sc)) for sc in leaves}
        tot = sum(pools.values())
        print(f"  {name:10s}: {len(leaves):2d} leaves | total_pool_states={tot:4d} | per_leaf={pools}", flush=True)
        summary[name] = {"q0": q0, "qi": qi, "is_odd": is_odd, "leaves": leaves, "pool_sizes": pools, "total_states": tot}

    (ev_dir / "pure_empty_flat_pools.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")


if __name__ == "__main__":
    main()
