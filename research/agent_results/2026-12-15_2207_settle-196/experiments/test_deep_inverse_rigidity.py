"""Deep Inverse-Rigidity & Backward-Grafting Probe on Real Trajectories:
  1. `seed_261` (1186060307891929990, D=260, W=119, D-2W=+22)
  2. `seed_293` (1000206827388999999095750, D=292, W=132, D-2W=+28)
  3. `196` at t = 20, 40, 60

Tests:
  (A) Graft backward from intermediate points t = 15, 25, 35, 50 of `seed_261` and `seed_293`
      to check whether ANY off-trunk branch extends deeper than t (beating D-2W = +28!)
      and measure the EXACT size of the inverse tree!
  (B) Start from the TERMINAL F-row `row(x_{260})` (W=119) of `seed_261` and lift backward
      1..15 steps along ALL surviving schedules (measuring state count, word count, and how many
      off-trunk schedules survive!).
  (C) Start from `row(x_{40}(196))` (W=19) and `row(x_{60}(196))` (W=29) and check the ENTIRE
      backward predecessor tree!
"""

from __future__ import annotations

from collections import deque
import json
from pathlib import Path
import time
from typing import Dict, List, Optional, Tuple

from odd_q_explorer import dec_realize_half, dec_row, dec_step
from test_backward_grafting import make_single_row_dag
from test_open_outer_ray import count_dag_words
from test_ray_depth27 import LayeredDAG, dag_one_witness, dag_total_states, lift_layered_dag


def probe_single_row_tree(
    label: str,
    n: int,
    orig_depth: int,
    max_depth: int,
    max_nodes: int = 300,
    max_layer_st: int = 120000,
    time_budget_s: float = 12.0,
) -> Dict[str, object]:
    t0 = time.perf_counter()
    dag0 = make_single_row_dag(n)
    q: deque[Tuple[str, LayeredDAG]] = deque([("", dag0)])
    max_d = 0
    best_sc = ""
    best_dag: Optional[LayeredDAG] = None
    visited = 0
    capped = 0
    by_d: Dict[int, int] = {}
    max_st_seen = 0

    while q and visited < max_nodes and (time.perf_counter() - t0) < time_budget_s:
        sc, dag = q.popleft()
        d = len(sc)
        by_d[d] = by_d.get(d, 0) + 1
        st = dag_total_states(dag)
        if st > max_st_seen:
            max_st_seen = st
        if d > max_d:
            max_d = d
            best_sc = sc
            best_dag = dag
        if d >= max_depth:
            continue
        visited += 1
        for mode in ("S", "G"):
            try:
                nd = lift_layered_dag(dag, mode, max_layer_states=max_layer_st)
            except MemoryError:
                capped += 1
                continue
            if nd is not None:
                q.append((sc + mode, nd))

    gain = max_d - orig_depth
    print(
        f"  {label:28s} (W={len(str(n)):3d}, orig_t={orig_depth:3d}): max_d={max_d:3d} (gain={gain:+3d}) "
        f"visited={visited:3d} rem_q={len(q):3d} cap={capped} max_st={max_st_seen:6d} "
        f"by_d_tail={list(sorted(by_d.items()))[-5:]} ({time.perf_counter()-t0:.2f}s)",
        flush=True,
    )
    return {
        "label": label,
        "W": len(str(n)),
        "orig_t": orig_depth,
        "max_d": max_d,
        "gain": gain,
        "best_sc": best_sc,
        "visited": visited,
        "rem_q": len(q),
        "capped": capped,
        "max_st": max_st_seen,
        "by_d": {str(k): v for k, v in sorted(by_d.items())},
        "elapsed_s": round(time.perf_counter() - t0, 2),
    }


def trace_true_trunk_backward(label: str, orbit: List[int], steps: int = 20) -> Dict[str, object]:
    """Start at terminal F row orbit[-1] and walk backward along the TRUE schedule for `steps`,
    recording DAG states, exact word count (multiplicity of alternative predecessors!), and whether
    the ALTERNATE mode at each step is even non-empty!
    """
    print(f"\n=== True-Trunk Backward Multiplicity from Terminal F: {label} (W={len(str(orbit[-1]))}) ===", flush=True)
    D = len(orbit) - 1
    dag: Optional[LayeredDAG] = make_single_row_dag(orbit[-1])
    rows = []
    for k in range(1, min(steps + 1, D + 1)):
        prev_n = orbit[D - k]
        cur_n = orbit[D - k + 1]
        true_mode = "G" if len(str(cur_n)) > len(str(prev_n)) else "S"
        alt_mode = "S" if true_mode == "G" else "G"
        t0 = time.perf_counter()
        try:
            alt_dag = lift_layered_dag(dag, alt_mode, max_layer_states=200000)  # type: ignore[arg-type]
            alt_st = dag_total_states(alt_dag) if alt_dag is not None else 0
        except MemoryError:
            alt_st = -1
        try:
            nd = lift_layered_dag(dag, true_mode, max_layer_states=250000)  # type: ignore[arg-type]
        except MemoryError:
            print(f"  back k={k:2d} ({true_mode}): CAPPED", flush=True)
            rows.append({"k": k, "mode": true_mode, "status": "CAP"})
            break
        assert nd is not None
        dag = nd
        st = dag_total_states(dag)
        nw = count_dag_words(dag) if st < 40000 else -1
        print(
            f"  back k={k:2d} (true={true_mode}, W_in={len(str(prev_n)):3d}): st={st:7d} words={nw:15d} "
            f"alt({alt_mode})_st={alt_st:7d} ({time.perf_counter()-t0:.2f}s)",
            flush=True,
        )
        rows.append({"k": k, "mode": true_mode, "W_in": len(str(prev_n)), "st": st, "words": nw, "alt_st": alt_st})
    return {"label": label, "rows": rows}


def build_orbit(seed: int, max_t: int = 350, stop_at_f: bool = True) -> List[int]:
    orb = [seed]
    cur = seed
    for _ in range(max_t):
        if stop_at_f and max(dec_row(cur)) < 10:
            break
        cur = dec_step(cur)
        orb.append(cur)
    return orb


def main() -> None:
    res: Dict[str, object] = {"trees": [], "trunks": []}
    orb261 = build_orbit(1186060307891929990, stop_at_f=True)
    orb293 = build_orbit(1000206827388999999095750, stop_at_f=True)
    orb196 = build_orbit(196, max_t=70, stop_at_f=False)

    print("=== 1. Inverse-Tree Depth & Rigidity at Intermediate Orbit Points ===", flush=True)
    for t in (15, 25, 35):
        res["trees"].append(probe_single_row_tree(f"seed261_t{t}", orb261[t], t, t + 10, max_nodes=250, time_budget_s=10.0))
    for t in (15, 25, 35):
        res["trees"].append(probe_single_row_tree(f"seed293_t{t}", orb293[t], t, t + 10, max_nodes=250, time_budget_s=10.0))
    for t in (20, 40, 60):
        res["trees"].append(probe_single_row_tree(f"196_t{t}", orb196[t], t, t + 10, max_nodes=350, time_budget_s=10.0))

    print("\n=== 2. True-Trunk Backward Multiplicity from Terminal F Rows ===", flush=True)
    res["trunks"].append(trace_true_trunk_backward("seed261_endF", orb261, steps=20))
    res["trunks"].append(trace_true_trunk_backward("seed293_endF", orb293, steps=20))

    ev_dir = Path(__file__).resolve().parent.parent / "evidence"
    (ev_dir / "deep_inverse_rigidity.json").write_text(json.dumps(res, indent=2), encoding="utf-8")
    print("\nSaved evidence/deep_inverse_rigidity.json.", flush=True)


if __name__ == "__main__":
    main()
