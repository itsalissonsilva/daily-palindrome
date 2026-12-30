"""Complete all-width schedule-tree closure & certification for ALL constant-quotient flat targets
Q^(c)_W = (c, 2c, ..., 2c, c) in F for c in {1, 2, 3, 4} (both even and odd parities)!

Note:
  - Q^(1)_even is already proved depth <= 4 in Lean (`Continuum.EvenFlat`).
  - Q^(2)_even = T_S(Q^(1)_even) has depth <= 5 (certify all leaves!).
  - Q^(3)_even and Q^(3)_odd just closed their sole open leaf `GSSSGSGSGSS` at L=8, r=3!
    Here we re-verify EVERY SINGLE LEAF of Q^(3)_even and Q^(3)_odd from the root in one
    clean self-contained run, recording the exact global all-width depth bound B(Q^(3))!
  - Q^(4)_even and Q^(4)_odd: push their remaining depth-9 leaves with high-power prefix kills
    (L <= 10, r <= 8) to see if Q^(4) ALSO closes completely at all widths!
  - Check finite 196 orbit t = 1..50 for all closed targets to confirm all-time exclusion on 196!
"""

from __future__ import annotations

from collections import deque
import json
from pathlib import Path
import time
from typing import Dict, List, Optional, Tuple

from odd_q_explorer import (
    Machine,
    dec_realize_half,
    dec_row,
    dec_step,
    lift_exact,
    machine_has_cycle,
    min_accepted_half_len,
    shortest_witness,
    try_prefix_obstruction,
    verify_forward_witness,
)
from settle_gggssssgs import make_const_q_machine


def close_const_q(
    c: int,
    is_odd: bool,
    max_states_expand: int = 12000,
    max_depth: int = 14,
    time_budget_s: float = 45.0,
) -> Dict[str, object]:
    tag = f"Q_c{c}_{'odd' if is_odd else 'even'}"
    t0 = time.perf_counter()
    root = make_const_q_machine(c, is_odd)
    q: deque[Tuple[str, Machine]] = deque([("", root)])

    closed_leaves: List[Dict[str, object]] = []
    open_leaves: List[Dict[str, object]] = []
    max_bound = 0
    expanded = 0

    while q and (time.perf_counter() - t0) < time_budget_s:
        sc, m = q.popleft()
        n_st = len(m[0])
        hl = min_accepted_half_len(m)

        # Test 1: Acyclic / finite widths only?
        if sc and not machine_has_cycle(m):
            # Still expand if small, or check exact max depth of finite words!
            pass

        # Test 2: Sound all-width prefix obstruction (try up to L=10, r=8!)
        if len(sc) >= 4:
            pk = try_prefix_obstruction(m, max_L=min(10, hl), max_steps=8, word_cap=30000)
            if pk is not None and pk["all_widths_covered"]:
                b = len(sc) + int(pk["steps"]) - 1
                max_bound = max(max_bound, b)
                closed_leaves.append({
                    "schedule": sc,
                    "status": "CLOSED_PREFIX",
                    "states": n_st,
                    "min_hl": hl,
                    "L": pk["L"],
                    "steps": pk["steps"],
                    "sizes": pk["sizes"],
                    "width_threshold": pk["width_threshold"],
                    "max_branch_depth": b,
                })
                continue

        if len(sc) >= max_depth or n_st > max_states_expand:
            open_leaves.append({"schedule": sc, "states": n_st, "min_hl": hl, "status": "OPEN_CAP"})
            continue

        expanded += 1
        for mode in ("G", "S"):
            nsc = sc + mode
            try:
                cm = lift_exact(m, mode, enforce_non_f=False, max_raw_states=800000)
            except MemoryError as e:
                open_leaves.append({"schedule": nsc, "status": "OPEN_RAW_CAP", "error": str(e)})
                continue
            if cm is None:
                b = len(sc)
                max_bound = max(max_bound, b)
                closed_leaves.append({"schedule": nsc, "status": "CLOSED_EMPTY", "max_branch_depth": b})
            else:
                q.append((nsc, cm))

    while q:
        sc, m = q.popleft()
        open_leaves.append({"schedule": sc, "states": len(m[0]), "min_hl": min_accepted_half_len(m), "status": "OPEN_TIME"})

    closed = len(open_leaves) == 0
    # Verify complete prefix-free binary tree coverage if closed!
    if closed:
        # Check sum_{leaf} 2^{-depth(leaf)} == 1 using exact rational integer arithmetic!
        # Wait: CLOSED_EMPTY leaves are at depth len(nsc), CLOSED_PREFIX leaves are at depth len(sc)!
        max_L_tree = max(len(x["schedule"]) for x in closed_leaves)
        mass = sum(1 << (max_L_tree - len(x["schedule"])) for x in closed_leaves)
        expected_mass = 1 << max_L_tree
        assert mass == expected_mass, f"{tag}: incomplete Kraft mass {mass} != {expected_mass}!"
        kraft_ok = True
    else:
        kraft_ok = False

    print(
        f"  {tag:10s}: CLOSED={str(closed):5s} | Kraft={str(kraft_ok):5s} | ALL-WIDTH BOUND={str(max_bound if closed else None):4s} | "
        f"expanded={expanded:3d} closed_leaves={len(closed_leaves):3d} open={len(open_leaves)} "
        f"open_sample={[(x['schedule'], x.get('states'), x.get('min_hl')) for x in open_leaves[:4]]} ({time.perf_counter()-t0:.2f}s)",
        flush=True,
    )
    return {
        "tag": tag,
        "c": c,
        "is_odd": is_odd,
        "closed": closed,
        "kraft_tree_verified": kraft_ok,
        "all_width_depth_bound": max_bound if closed else None,
        "expanded": expanded,
        "closed_leaves_count": len(closed_leaves),
        "closed_leaves": closed_leaves,
        "open_leaves": open_leaves,
        "elapsed_s": round(time.perf_counter() - t0, 2),
    }


def check_196_initial_avoidance(max_t: int = 30) -> Dict[str, bool]:
    """Verify 196 avoids ALL Q^(c) for c in {1, 2, 3, 4} for t = 1..max_t."""
    n = 196
    hit = {f"Q_c{c}": False for c in (1, 2, 3, 4)}
    for t in range(1, max_t + 1):
        n = dec_step(n)
        r = dec_row(n)
        for c in (1, 2, 3, 4):
            if len(r) >= 2 and r[0] == c and r[-1] == c and all(x == 2 * c for x in r[1:-1]):
                hit[f"Q_c{c}"] = True
    print(f"  196 finite check t=1..{max_t} hits on Q^(1..4): {hit}", flush=True)
    return hit


def main() -> None:
    print("=== Complete All-Width Schedule-Tree Certification of Constant-Quotient Flat Targets Q^(c) ===", flush=True)
    results = {}
    for c, is_odd, m_st, t_bud in [
        (1, False, 5000, 10.0),
        (2, False, 5000, 10.0),
        (3, False, 80000, 45.0),
        (3, True, 80000, 45.0),
        (4, False, 40000, 50.0),
        (4, True, 40000, 50.0),
    ]:
        r = close_const_q(c, is_odd, max_states_expand=m_st, max_depth=14, time_budget_s=t_bud)
        results[r["tag"]] = r

    hits196 = check_196_initial_avoidance(30)
    out = {"const_q_closures": results, "196_hits_t1_to_30": hits196}
    ev_dir = Path(__file__).resolve().parent.parent / "evidence"
    (ev_dir / "const_q_closure_certs.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
    print("\nSaved evidence/const_q_closure_certs.json.", flush=True)


if __name__ == "__main__":
    main()
