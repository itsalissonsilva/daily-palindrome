"""EXACT Backward-Grafting & Inverse-Tree Depth Experiment on Record Delayed Palindromes!

Question:
  Given a known delayed palindrome orbit x_0 -> x_1 -> ... -> x_D in F (width W, excess E = D - 2W),
  what is the EXACT backward predecessor tree of the single folded row `row(x_t)` for t = 0, 1, 2, ..., 25?
  Specifically:
    1. Does `row(x_0)` itself have ANY folded-row predecessor (extending D -> D+1, D+2, ... at FIXED W)?!
    2. For t = 1..15, does `row(x_t)` have an ALTERNATIVE backward predecessor branch of length > t
       (e.g., taking more `S` steps than the original orbit!), immediately increasing D at fixed W
       and pushing `D - 2W` strictly higher?!
    3. How fast does the off-trunk inverse tree of a real T-orbit point `row(x_t)` grow or die?!
       (This directly measures the branching structure of T^{-k} on real trajectories and tests
       whether iterated backward grafting can construct counterexamples pushing D - 2W toward +348!)
"""

from __future__ import annotations

from collections import deque
import json
from pathlib import Path
import time
from typing import Dict, List, Optional, Tuple

from odd_q_explorer import (
    dec_realize_half,
    dec_row,
    dec_step,
    verify_forward_witness,
)
from test_ray_depth27 import (
    LayeredDAG,
    dag_one_witness,
    dag_total_states,
    lift_layered_dag,
    minimize_layered_dag,
)


def make_single_row_dag(n: int) -> LayeredDAG:
    """Exact 1-word layered DAG for the single folded row of integer n."""
    r = dec_row(n)
    W = len(r)
    h = W // 2
    is_odd = (W % 2 == 1)
    layers: List[object] = []
    for c in range(h):
        layers.append([{r[c]: (0,)}])
    if is_odd:
        layers.append([frozenset({r[h]})])
    else:
        layers.append([frozenset({-1})])
    return layers, is_odd


def analyze_orbit_backward(name: str, seed: int, max_graft_t: int = 12, max_extra_d: int = 12) -> Dict[str, object]:
    print(f"\n=== Backward-Grafting Analysis: {name} (seed={seed}, U={len(str(seed))}) ===", flush=True)
    # Trace forward to First-F!
    orbit = [seed]
    cur = seed
    orig_sched = ""
    while True:
        r = dec_row(cur)
        if max(r) < 10:
            break
        nxt = dec_step(cur)
        orig_sched = ("G" if len(str(nxt)) > len(str(cur)) else "S") + orig_sched
        cur = nxt
        orbit.append(cur)
        if len(orbit) > 500:
            raise AssertionError("did not hit F")
    D0 = len(orbit) - 1
    W0 = len(str(orbit[-1]))
    print(f"  Original: U={len(str(seed))}, D={D0}, W={W0}, D-2W={D0 - 2*W0:+d}", flush=True)

    # First check direct backward tree from t = 0..max_graft_t!
    graft_results = []
    best_gain = 0
    best_new_seed = None
    best_new_D = D0

    for t in range(0, min(max_graft_t + 1, D0)):
        t0 = time.perf_counter()
        dag0 = make_single_row_dag(orbit[t])
        # BFS backward up to depth `t + max_extra_d`, tracking deepest surviving schedule!
        q: deque[Tuple[str, LayeredDAG]] = deque([("", dag0)])
        max_d_found = 0
        best_dag: Optional[LayeredDAG] = None
        best_sc = ""
        nodes_visited = 0
        capped = 0
        depth_limit = t + max_extra_d

        while q and nodes_visited < 250 and (time.perf_counter() - t0) < 6.0:
            sc, dag = q.popleft()
            d = len(sc)
            if d > max_d_found:
                max_d_found = d
                best_dag = dag
                best_sc = sc
            if d >= depth_limit:
                continue
            nodes_visited += 1
            # Prefer S first (adds depth without shrinking width!), then G
            for mode in ("S", "G"):
                try:
                    nd = lift_layered_dag(dag, mode, max_layer_states=80000)
                except MemoryError:
                    capped += 1
                    continue
                if nd is not None:
                    q.append((sc + mode, nd))

        gain = max_d_found - t
        new_seed_str = None
        verified_first_f = False
        if gain > 0 and best_dag is not None:
            hw, ctr = dag_one_witness(best_dag)
            wn = dec_realize_half(hw, None if ctr == -1 else ctr)
            # Independently verify forward from `wn` to F!
            c2 = wn
            d_chk = 0
            while max(dec_row(c2)) >= 10:
                c2 = dec_step(c2)
                d_chk += 1
                if d_chk > D0 + 100:
                    break
            if d_chk == D0 + gain and dec_row(c2) == dec_row(orbit[-1]):
                verified_first_f = True
                new_seed_str = str(wn)
                if gain > best_gain:
                    best_gain = gain
                    best_new_seed = new_seed_str
                    best_new_D = d_chk

        print(
            f"  t={t:2d} (W_t={len(str(orbit[t])):3d}): max_back_d={max_d_found:2d} (gain={gain:+2d}) "
            f"visited={nodes_visited:3d} rem_q={len(q):3d} cap={capped} verified={verified_first_f} "
            f"({time.perf_counter()-t0:.2f}s)",
            flush=True,
        )
        graft_results.append({
            "t": t,
            "W_t": len(str(orbit[t])),
            "max_back_d": max_d_found,
            "gain": gain,
            "best_back_sched": best_sc,
            "visited": nodes_visited,
            "rem_q": len(q),
            "capped": capped,
            "verified_first_f": verified_first_f,
            "new_seed": new_seed_str,
        })

    if best_gain > 0:
        print(
            f"  >>> IMPROVED {name}: D={D0} -> D={best_new_D} (+{best_gain}) at FIXED W={W0} "
            f"(D-2W: {D0-2*W0:+d} -> {best_new_D-2*W0:+d})! seed={best_new_seed}",
            flush=True,
        )
    return {
        "name": name,
        "orig_seed": str(seed),
        "orig_D": D0,
        "orig_W": W0,
        "orig_excess": D0 - 2 * W0,
        "best_gain": best_gain,
        "best_new_D": best_new_D,
        "best_new_excess": best_new_D - 2 * W0,
        "best_new_seed": best_new_seed,
        "grafts": graft_results,
    }


def main() -> None:
    res = {}
    controls = [
        ("seed_89", 89),
        ("seed_10911", 10911),
        ("seed_261_vanLandingham", 1186060307891929990),
        ("seed_293_world_rec", 1000206827388999999095750),
    ]
    for name, sd in controls:
        res[name] = analyze_orbit_backward(name, sd, max_graft_t=10, max_extra_d=14)

    ev_dir = Path(__file__).resolve().parent.parent / "evidence"
    (ev_dir / "backward_grafting_results.json").write_text(json.dumps(res, indent=2), encoding="utf-8")
    print("\nSaved evidence/backward_grafting_results.json.", flush=True)


if __name__ == "__main__":
    main()
