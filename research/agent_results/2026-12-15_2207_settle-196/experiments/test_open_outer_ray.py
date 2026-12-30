"""EXACT Open-Right-Boundary Layered DAG test for `GGGSSSS(GSSS)^k` on outer prefix (1, 2, 2, ..., 2)
PLUS exact death-mode dissection of H=39, 48, 63 at d=24..28!

THEOREM (Soundness of Open-Right-Boundary Layered DAG of fixed length L):
  Let T_0 = {(1, 2, 2, ..., 2)} of exact length L.
  For any step m in {'G', 'S'}, define OpenLift_m(D) on length-L layered DAGs by:
    - Start at layer 0 with node (0, FRAME_m).
    - For c = 0..L-1, apply exact EDGE_TBL transitions (requiring u > 0 at c = 0).
    - At layer L, mark ALL reachable nodes LIVE/ACCEPTING (ignoring center / right-boundary frame!).
    - Run backward co-reachability & O(N) bottom-up minimization.
  Then for ANY positive integer trajectory x_0 -> ... -> x_d following schedule s_1..s_d (newest first)
  ending at a row x_d whose outer L pair-sums are (1, 2, 2, ..., 2) AND whose half-length at EVERY
  step t = 0..d is >= L (which holds automatically whenever target half-length H_d >= L + ceil(g/2),
  where g = #G in schedule):
    the length-L outer prefix of x_0 MUST be accepted by OpenLift_{s_d}(...OpenLift_{s_1}(T_0)...).

  CONSEQUENCE: If OpenLift along a schedule becomes EMPTY at depth d, then NO full-width row of ANY
  width W >= 2*(L + ceil(g/2)) can realize that schedule!!
"""

from __future__ import annotations

import gc
import json
from pathlib import Path
import time
from typing import Dict, FrozenSet, List, Optional, Set, Tuple

from odd_q_explorer import (
    EDGE_TBL,
    FRAME_G,
    FRAME_S,
    lift_exact,
    make_odd_q_machine,
)
from test_ray_depth27 import (
    LayeredDAG,
    dag_total_states,
    extract_exact_hl_dag,
    lift_layered_dag,
    minimize_layered_dag,
)


def make_open_q_prefix_dag(L: int) -> LayeredDAG:
    """Length-L layered DAG accepting ONLY (1, 2, 2, ..., 2) with universal right-boundary accept."""
    layers: List[object] = []
    layers.append([{1: (0,)}])
    for _ in range(1, L):
        layers.append([{2: (0,)}])
    layers.append([frozenset({-1})])  # dummy accept marker
    return layers, True


def lift_open_dag(dag: LayeredDAG, mode: str, max_layer_states: int = 800000) -> Optional[LayeredDAG]:
    """EXACT open-right-boundary lift of a length-L layered DAG (length L stays L!)."""
    old_layers, old_odd = dag
    L = len(old_layers) - 1
    growth = mode == "G"
    start_frame = FRAME_G if growth else FRAME_S

    layer_ids: List[Dict[Tuple[int, Tuple[int, int, int]], int]] = [{(0, start_frame): 0}]
    layer_nodes: List[List[Tuple[int, Tuple[int, int, int]]]] = [[(0, start_frame)]]
    layer_adj: List[List[Dict[int, List[int]]]] = []

    for c in range(L):
        old_adj_c: List[Dict[int, Tuple[int, ...]]] = old_layers[c]  # type: ignore[assignment]
        nxt_ids: Dict[Tuple[int, Tuple[int, int, int]], int] = {}
        nxt_nodes: List[Tuple[int, Tuple[int, int, int]]] = []
        cur_adj: List[Dict[int, List[int]]] = []
        is_col0 = c == 0
        for oi, frame in layer_nodes[c]:
            amap: Dict[int, List[int]] = {}
            for q, dsts in old_adj_c[oi].items():
                eds = EDGE_TBL.get((frame, q))
                if not eds:
                    continue
                for u, nf in eds:
                    if is_col0 and u == 0:
                        continue
                    bucket = amap.get(u)
                    for j in dsts:
                        v = (j, nf)
                        tid = nxt_ids.get(v)
                        if tid is None:
                            tid = len(nxt_nodes)
                            if tid > max_layer_states:
                                raise MemoryError(f"open layer {c+1} exceeded {max_layer_states}")
                            nxt_ids[v] = tid
                            nxt_nodes.append(v)
                        if bucket is None:
                            bucket = [tid]
                            amap[u] = bucket
                        else:
                            bucket.append(tid)
            cur_adj.append(amap)
        if not nxt_nodes:
            return None
        layer_adj.append(cur_adj)
        layer_ids.append(nxt_ids)
        layer_nodes.append(nxt_nodes)

    # At layer L, ALL reachable nodes are live/accepting (open right boundary!)
    n_end = len(layer_nodes[L])
    new_layers: List[object] = [None] * (L + 1)
    new_layers[L] = [frozenset({-1})] * n_end
    remap_next = {i: i for i in range(n_end)}

    for c in range(L - 1, -1, -1):
        cur_live: List[int] = []
        cur_dicts: List[Dict[int, Tuple[int, ...]]] = []
        for i, amap in enumerate(layer_adj[c]):
            nd: Dict[int, Tuple[int, ...]] = {}
            for u, dsts in amap.items():
                kept = tuple(sorted({remap_next[j] for j in dsts if j in remap_next}))
                if kept:
                    nd[u] = kept
            if nd:
                cur_live.append(i)
                cur_dicts.append(nd)
        if not cur_live:
            return None
        remap_next = {old: idx for idx, old in enumerate(cur_live)}
        new_layers[c] = cur_dicts

    if 0 not in remap_next:
        return None
    return minimize_layered_dag((new_layers, old_odd ^ growth))


def count_dag_words(dag: LayeredDAG) -> int:
    layers, _ = dag
    H = len(layers) - 1
    dp = [len(f) for f in layers[H]]  # type: ignore[arg-type]
    for c in range(H - 1, -1, -1):
        adj_c = layers[c]
        ndp = [0] * len(adj_c)  # type: ignore[arg-type]
        for i, d in enumerate(adj_c):  # type: ignore[arg-type]
            s = 0
            for dsts in d.values():
                for j in dsts:
                    s += dp[j]
            ndp[i] = s
        dp = ndp
    return dp[0]


def dag_prefix_sets(dag: LayeredDAG, max_c: int = 10) -> List[List[int]]:
    layers, _ = dag
    H = len(layers) - 1
    out = []
    for c in range(min(max_c, H)):
        syms: Set[int] = set()
        for d in layers[c]:  # type: ignore[arg-type]
            syms.update(d.keys())
        out.append(sorted(syms))
    return out


def test_open_ray(L: int, max_k: int = 8) -> Dict[str, object]:
    print(f"\n=== Open-Right-Boundary Ray Test: L={L} on GGGSSSS(GSSS)^k ===", flush=True)
    t0 = time.perf_counter()
    dag: Optional[LayeredDAG] = make_open_q_prefix_dag(L)
    sched = "GGGSSSSG" + "SSSG" * max_k
    trace = []
    sc = ""
    for step_i, ch in enumerate(sched, start=1):
        try:
            dag = lift_open_dag(dag, ch, max_layer_states=500000)  # type: ignore[arg-type]
        except MemoryError as e:
            print(f"  d={step_i:2d} ({ch}): CAPPED ({e}) ({time.perf_counter()-t0:.2f}s)", flush=True)
            trace.append({"d": step_i, "ch": ch, "status": "CAP", "error": str(e)})
            break
        if dag is None:
            print(f"  !!! d={step_i:2d} ({sc+ch}): OPEN OUTER BOUNDARY IS EMPTY FOR ALL WIDTHS >= {2*L+step_i} !!!", flush=True)
            trace.append({"d": step_i, "ch": ch, "status": "EMPTY"})
            break
        sc += ch
        n_st = dag_total_states(dag)
        p0_5 = dag_prefix_sets(dag, 6)
        n_w = count_dag_words(dag) if n_st < 80000 else -1
        if ch == "G" or step_i >= 24 or step_i <= 8:
            print(
                f"  d={step_i:2d} ({ch}): st={n_st:7d} words={n_w:12d} p0..5={p0_5} ({time.perf_counter()-t0:.2f}s)",
                flush=True,
            )
        trace.append({"d": step_i, "ch": ch, "states": n_st, "words": n_w, "p0_5": p0_5})
    return {"L": L, "trace": trace, "elapsed_s": round(time.perf_counter() - t0, 2)}


def dissect_exact_death() -> Dict[str, object]:
    print("\n=== Exact Single-Width Death Mode for H=39, 48, 63 ===", flush=True)
    m8 = make_odd_q_machine()
    for ch in "GGGSSSSG":
        m8 = lift_exact(m8, ch, enforce_non_f=False, max_raw_states=2000000)
        assert m8 is not None

    out = {}
    for H in (39, 48, 63):
        dag = extract_exact_hl_dag(m8, H)
        assert dag is not None
        dag = minimize_layered_dag(dag)
        sc = "GGGSSSSG"
        steps_info = []
        for k in range(1, 7):
            alive = True
            for ch in "SSSG":
                nd = lift_layered_dag(dag, ch, max_layer_states=800000)
                if nd is None:
                    print(f"  H={H} DIED at d={len(sc)+1} ({sc+ch})!", flush=True)
                    steps_info.append({"d": len(sc) + 1, "ch": ch, "status": "EMPTY"})
                    alive = False
                    break
                dag = nd
                sc += ch
                n_st = dag_total_states(dag)
                n_w = count_dag_words(dag)
                p0_7 = dag_prefix_sets(dag, 8)
                steps_info.append({"d": len(sc), "ch": ch, "states": n_st, "words": n_w, "p0_7": p0_7})
                if ch == "G" or len(sc) >= 21:
                    print(f"  H={H} d={len(sc):2d} ({ch}): st={n_st:6d} words={n_w:10d} p0..5={p0_7[:6]}", flush=True)
            if not alive:
                break
        out[str(H)] = steps_info
        gc.collect()
    return out


def main() -> None:
    res = {"open_rays": {}, "exact_deaths": {}}
    for L in (12, 16, 20, 24):
        res["open_rays"][str(L)] = test_open_ray(L, max_k=7)
    res["exact_deaths"] = dissect_exact_death()

    ev_dir = Path(__file__).resolve().parent.parent / "evidence"
    (ev_dir / "open_outer_ray_test.json").write_text(json.dumps(res, indent=2), encoding="utf-8")
    print("\nSaved evidence/open_outer_ray_test.json.", flush=True)


if __name__ == "__main__":
    main()
