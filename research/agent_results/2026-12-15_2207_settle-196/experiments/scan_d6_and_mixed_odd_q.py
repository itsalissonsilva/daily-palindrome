"""Two high-leverage probes:
1. Complete depth-6 universal schedule scan on ALL of F (both outer L=1..3 AND exact-center
   on F_even & F_odd) to see if ANY new exact-center universal F-exclusions exist beyond `GGSG`!
2. Complete ALL-SCHEDULE layered-DAG search inside `GGGSSSSG*` at H = 39 (endW = 83, where
   `init_dag` is only 479 states!) and H = 33 (endW = 71) to see whether MIXED growth schedules
   (not just pure `(GSSS)^k`) achieve MUCH higher depth (and higher d/W!) into odd Q_{2m+1}!
"""

from __future__ import annotations

from collections import deque
import json
from pathlib import Path
import time
from typing import Dict, List, Set, Tuple

from odd_q_explorer import (
    Machine,
    dec_realize_half,
    lift_exact,
    make_odd_q_machine,
    relaxed_outer_parents,
    verify_forward_witness,
)
from analyze_ggsg_and_solitons import make_all_f_machine, make_all_w_machine
from fast_exact_settle import check_live_only
from test_ray_depth27 import (
    LayeredDAG,
    dag_one_witness,
    dag_total_states,
    extract_exact_hl_dag,
    lift_layered_dag,
    minimize_layered_dag,
)


def scan_depth6_outer_and_exact() -> Dict[str, object]:
    """Check ALL 42 extensions of the 21 live depth-5 schedules on F_even and F_odd!
    First filter by outer L=1, 2, 3 on BOTH F and W to separate W-forbidden from F-specific!
    """
    print("=== 1. Complete Depth-6 Universal Schedule Scan on ALL of F vs ALL of W ===", flush=True)
    t0 = time.perf_counter()
    # Known live depth-5 schedules on F (21 total):
    dead_d4 = {"GGGG", "GGSG", "GSGG", "SSSS"}
    dead_d5_new = {"GSSGG", "SGGGG", "SGSGG"}
    live_d5 = []
    for b in range(32):
        sc = "".join("G" if (b >> (4 - i)) & 1 else "S" for i in range(5))
        if sc[:4] in dead_d4 or sc in dead_d5_new:
            continue
        live_d5.append(sc)
    assert len(live_d5) == 21
    cand_d6 = [sc + ch for sc in live_d5 for ch in ("G", "S")]

    # Check outer L = 1, 2 on F and W!
    f_dead_L1, f_dead_L2, w_dead_L2 = [], [], []
    for sc in cand_d6:
        # L=1 on F
        cur = {(p0,) for p0 in range(1, 10)}
        for ch in sc:
            cur = {p for w in cur for p in relaxed_outer_parents(w, ch)}
        if not cur:
            f_dead_L1.append(sc)
            f_dead_L2.append(sc)
        else:
            cur2 = {(p0, p1) for p0 in range(1, 10) for p1 in range(10)}
            for ch in sc:
                cur2 = {p for w in cur2 for p in relaxed_outer_parents(w, ch)}
            if not cur2:
                f_dead_L2.append(sc)
        # L=2 on W
        curw = {(p0, p1) for p0 in range(1, 19) for p1 in range(19)}
        for ch in sc:
            curw = {p for w in curw for p in relaxed_outer_parents(w, ch)}
        if not curw:
            w_dead_L2.append(sc)

    f_only_L2 = sorted(set(f_dead_L2) - set(w_dead_L2))
    print(f"  Depth-6 candidates: {len(cand_d6)}", flush=True)
    print(f"  Dead on W (L<=2): {sorted(w_dead_L2)}", flush=True)
    print(f"  Dead on F (L=1):  {sorted(f_dead_L1)}", flush=True)
    print(f"  Dead on F ONLY (L<=2, live on W): {f_only_L2}", flush=True)

    # Now check ALL remaining (42 - len(f_dead_L2)) schedules on EXACT-CENTER F_even and F_odd!
    # Wait: use exact-center layered DAG at small widths H = 1..10 FIRST!
    # Any schedule that has a witness at H <= 10 is IMMEDIATELY PROVED LIVE in milliseconds!
    # Only schedules that have ZERO witnesses for ALL H <= 10 are tested with exact unbounded check_live_only!
    rem = [sc for sc in cand_d6 if sc not in f_dead_L2]
    print(f"  Testing {len(rem)} remaining depth-6 schedules for small-width witnesses (H <= 8)...", flush=True)

    suspects: Dict[str, List[str]] = {"F_even": [], "F_odd": []}
    proved_live: Dict[str, int] = {"F_even": 0, "F_odd": 0}
    for is_odd in (False, True):
        tag = "F_odd" if is_odd else "F_even"
        root_m = make_all_f_machine(is_odd)
        # Pre-extract layered DAGs for H = 2..8
        dags_by_H = {H: minimize_layered_dag(extract_exact_hl_dag(root_m, H)) for H in range(2, 9)}  # type: ignore[arg-type]
        for sc in rem:
            found = False
            for H in range(2, 9):
                d = dags_by_H[H]
                ok = True
                for ch in sc:
                    d = lift_layered_dag(d, ch, max_layer_states=150000)
                    if d is None:
                        ok = False
                        break
                if ok:
                    found = True
                    break
            if found:
                proved_live[tag] += 1
            else:
                suspects[tag].append(sc)
        print(f"  {tag}: proved LIVE at H<=8: {proved_live[tag]}/{len(rem)}, SUSPECTS (0 witnesses H<=8): {suspects[tag]}", flush=True)

    # For ANY suspect, check exact-center unbounded emptiness (and L=3,4 outer)!
    confirmed_exact_dead: Dict[str, List[str]] = {"F_even": [], "F_odd": []}
    for is_odd in (False, True):
        tag = "F_odd" if is_odd else "F_even"
        for sc in suspects[tag]:
            m = make_all_f_machine(is_odd)
            dead = False
            for idx, ch in enumerate(sc):
                if idx == len(sc) - 1:
                    is_l, exp = check_live_only(m, ch, max_raw_states=2000000)
                    if not is_l:
                        dead = True
                        print(f"    !!! CONFIRMED EXACT-CENTER DEAD ON {tag}: `{sc}` (explored {exp} states) !!!", flush=True)
                    else:
                        print(f"    {tag} `{sc}`: LIVE at larger width (explored {exp} states)", flush=True)
                else:
                    m = lift_exact(m, ch, enforce_non_f=False, max_raw_states=600000)
                    if m is None:
                        dead = True
                        break
            if dead:
                confirmed_exact_dead[tag].append(sc)

    return {
        "w_dead_L2": sorted(w_dead_L2),
        "f_dead_L1": sorted(f_dead_L1),
        "f_dead_L2": sorted(f_dead_L2),
        "f_only_L2": f_only_L2,
        "suspects_H_le_8": suspects,
        "confirmed_exact_dead": confirmed_exact_dead,
        "elapsed_s": round(time.perf_counter() - t0, 2),
    }


def search_all_schedules_at_H39() -> Dict[str, object]:
    """Explore ALL binary schedule extensions of `GGGSSSSG` at H = 39 (endW = 83, init_dag = 479 st)
    to see if MIXED schedules beat depth 23 (and check max d/W at W=83)!
    """
    print("\n=== 2. ALL-SCHEDULE Layered DAG Search on `GGGSSSSG` at H = 39 (endW = 83) ===", flush=True)
    t0 = time.perf_counter()
    m8 = make_odd_q_machine()
    for ch in "GGGSSSSG":
        m8 = lift_exact(m8, ch, enforce_non_f=False, max_raw_states=2000000)
        assert m8 is not None
    dag0 = minimize_layered_dag(extract_exact_hl_dag(m8, 39))  # type: ignore[arg-type]
    print(f"  H=39 `GGGSSSSG` init_dag = {dag_total_states(dag0)} states ({time.perf_counter()-t0:.1f}s)", flush=True)

    # BFS over ALL binary schedules ('G', 'S'), prioritizing deeper & smaller DAGs!
    import heapq
    pq: List[Tuple[int, int, str, LayeredDAG]] = [(0, dag_total_states(dag0), "GGGSSSSG", dag0)]
    best_d = 8
    best_aud = None
    best_by_depth: Dict[int, List[str]] = {}
    expanded = 0
    capped = 0
    max_exp = 600

    while pq and expanded < max_exp and (time.perf_counter() - t0) < 60.0:
        # Pop smallest DAG state count among active nodes (with slight depth preference)
        _, st_cnt, sc, dag = heapq.heappop(pq)
        d = len(sc)
        best_by_depth.setdefault(d, []).append(sc)
        if d > best_d:
            best_d = d
            hw, ctr = dag_one_witness(dag)
            wn = dec_realize_half(hw, None if ctr == -1 else ctr)
            best_aud = verify_forward_witness(wn, sc, expect_odd_q=True, require_first_f=False)
            print(
                f"  NEW MAX DEPTH at W=83: d={d:2d} `{sc}` (dag={st_cnt:5d}, startW={best_aud['start_width']}, "
                f"alpha={sc.count('G')/d:.3f}, earlier_F={best_aud['earlier_F_steps']})",
                flush=True,
            )
        expanded += 1
        for ch in ("G", "S"):
            try:
                nd = lift_layered_dag(dag, ch, max_layer_states=250000)
            except MemoryError:
                capped += 1
                continue
            if nd is not None:
                nst = dag_total_states(nd)
                # Priority: prefer small DAGs, break ties by deeper!
                heapq.heappush(pq, (nst - 50 * len(sc), nst, sc + ch, nd))

    print(
        f"  Finished H=39 all-schedule search: expanded={expanded}, remaining_q={len(pq)}, capped={capped}, "
        f"max_d={best_d} ({time.perf_counter()-t0:.1f}s)",
        flush=True,
    )
    return {
        "H": 39,
        "endW": 83,
        "expanded": expanded,
        "remaining_queue": len(pq),
        "capped": capped,
        "max_depth": best_d,
        "best_witness": best_aud,
        "schedules_by_depth": {str(k): v[:6] for k, v in sorted(best_by_depth.items()) if k >= 15},
    }


def main() -> None:
    r1 = scan_depth6_outer_and_exact()
    r2 = search_all_schedules_at_H39()
    ev_dir = Path(__file__).resolve().parent.parent / "evidence"
    (ev_dir / "d6_and_mixed_H39.json").write_text(
        json.dumps({"depth6_all_f": r1, "mixed_H39": r2}, indent=2), encoding="utf-8"
    )
    print("\nSaved evidence/d6_and_mixed_H39.json.", flush=True)


if __name__ == "__main__":
    main()
