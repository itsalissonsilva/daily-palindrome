"""EXACT Open-Left-Boundary (PURE CENTER-OUTWARD) Layered DAG test for `GGGSSSS(GSSS)^k` on odd Q_{2m+1}!

THEOREM (Soundness of Open-Left-Boundary / Pure Center Layered DAG of fixed length L):
  Let C_0 = {(2, 2, ..., 2 | ctr=2)} of length L (representing the innermost L columns + center of Q_{2m+1}).
  For any step m in {'G', 'S'}, define CenterLift_m(D) on length-L layered DAGs (where layer 0 is the
  open left cut, and layer L is the exact center!):
    - Start at layer 0 with ALL pairs (oi, frame) for ALL states oi in old_layers[0] and ALL valid frames
      (4 frames for S: a,b in {0,1}, h=10; 40 frames for G: a,b in {0,1}, h in 0..9)!
    -Wait: if old_odd=False and mode='G', H_new = H_old - 1! To keep the open-left cut SOUND at EVERY step:
      at layer 0 of `old_layers`, dropping 1 column on the left means starting from `old_layers[1]` with ALL
      frames, OR starting with length L0 = L + ceil(g/2) and letting H shrink by 1 whenever (growth and not old_odd)!
      YES!! Starting with L0 = 28 (or 32) and simply letting H_new = H_old - 1 when (growth and not old_odd)
      is 100% EXACT and avoids ANY ambiguity:
      At layer 0: ALL (oi, frame) with oi in range(len(old_layers[0])) and frame in ALL_FRAMES(mode)!
      At c = 0..H_new-1: exact EDGE_TBL transitions (NO u > 0 restriction since col 0 is in the interior!).
      At layer H_new: EXACT center equation from `lift_layered_dag`!
      Backward co-reachability from live centers + O(N) bottom-up minimization (preserving ALL live layer-0 nodes)!
  CONSEQUENCE:
    1. Every valid full-width trajectory x_0 -> ... -> x_d = Q_{2m+1} with target half-length H_d >= L0
       MUST have its innermost H_new columns + center accepted by CenterLift!
    2. If CenterLift becomes EMPTY at depth d, then NO odd Q_{2m+1} of ANY width W >= 2*L0 + 1 can survive depth d!
    3. If CenterLift stays ALIVE through d=36, then NEITHER the outer boundary NOR the center kills GGGSSSS(GSSS)^k!
"""

from __future__ import annotations

import gc
import json
from pathlib import Path
import time
from typing import Dict, FrozenSet, List, Optional, Set, Tuple

from odd_q_explorer import EDGE_TBL
from test_ray_depth27 import LayeredDAG, dag_total_states, minimize_layered_dag

ALL_FRAMES_S = [(a, b, 10) for a in (0, 1) for b in (0, 1)]
ALL_FRAMES_G = [(a, b, h) for a in (0, 1) for b in (0, 1) for h in range(10)]


def make_open_center_q_dag(L0: int) -> LayeredDAG:
    """Length-L0 layered DAG accepting ONLY (2, 2, ..., 2 | ctr=2) at the center."""
    layers: List[object] = []
    for _ in range(L0):
        layers.append([{2: (0,)}])
    layers.append([frozenset({2})])
    return layers, True


def lift_open_center_dag(dag: LayeredDAG, mode: str, max_layer_states: int = 800000) -> Optional[LayeredDAG]:
    """Exact open-left-boundary (pure center-outward) lift!
    Note: at layer 0 we can have MULTIPLE live start nodes (all (oi, frame)), so we preserve them all!
    """
    old_layers, old_odd = dag
    H_old = len(old_layers) - 1
    growth = mode == "G"
    is_odd = old_odd ^ growth
    H_new = (H_old - 1) if (growth and not old_odd) else H_old
    if H_new < 1:
        return None

    frames0 = ALL_FRAMES_G if growth else ALL_FRAMES_S
    n_old0 = len(old_layers[0])  # type: ignore[arg-type]

    # Layer 0: ALL (oi, frame) pairs!
    init_nodes: List[Tuple[int, Tuple[int, int, int]]] = [
        (oi, fr) for oi in range(n_old0) for fr in frames0
    ]
    layer_ids: List[Dict[Tuple[int, Tuple[int, int, int]], int]] = [
        {v: i for i, v in enumerate(init_nodes)}
    ]
    layer_nodes: List[List[Tuple[int, Tuple[int, int, int]]]] = [init_nodes]
    layer_adj: List[List[Dict[int, List[int]]]] = []

    for c in range(H_new):
        old_adj_c: List[Dict[int, Tuple[int, ...]]] = old_layers[c]  # type: ignore[assignment]
        nxt_ids: Dict[Tuple[int, Tuple[int, int, int]], int] = {}
        nxt_nodes: List[Tuple[int, Tuple[int, int, int]]] = []
        cur_adj: List[Dict[int, List[int]]] = []
        for oi, frame in layer_nodes[c]:
            amap: Dict[int, List[int]] = {}
            for q, dsts in old_adj_c[oi].items():
                eds = EDGE_TBL.get((frame, q))
                if not eds:
                    continue
                for u, nf in eds:
                    # NO u > 0 restriction because layer 0 is in the interior!
                    bucket = amap.get(u)
                    for j in dsts:
                        v = (j, nf)
                        tid = nxt_ids.get(v)
                        if tid is None:
                            tid = len(nxt_nodes)
                            if tid > max_layer_states:
                                raise MemoryError(f"center layer {c+1} exceeded {max_layer_states}")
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

    # EXACT center evaluation at layer H_new!
    fins_H: List[FrozenSet[int]] = []
    live_next: Set[int] = set()
    if is_odd:
        if growth:
            old_adj_last: List[Dict[int, Tuple[int, ...]]] = old_layers[H_new]  # type: ignore[assignment]
            old_fins_end: List[FrozenSet[int]] = old_layers[H_old]  # type: ignore[assignment]
            for idx, (oi, (a, b, h)) in enumerate(layer_nodes[H_new]):
                cs: Set[int] = set()
                o_adj = old_adj_last[oi]
                for p in range(0, 19, 2):
                    top, d = divmod(p + a, 10)
                    if top != b:
                        continue
                    dsts = o_adj.get(d + h)
                    if dsts and any(-1 in old_fins_end[j] for j in dsts):
                        cs.add(p)
                if cs:
                    live_next.add(idx)
                fins_H.append(frozenset(cs))
        else:
            old_fins_end = old_layers[H_old]  # type: ignore[assignment]
            for idx, (oi, (a, b, _)) in enumerate(layer_nodes[H_new]):
                cs = set()
                o_acc = old_fins_end[oi]
                for p in range(0, 19, 2):
                    top, d = divmod(p + a, 10)
                    if top == b and (2 * d) in o_acc:
                        cs.add(p)
                if cs:
                    live_next.add(idx)
                fins_H.append(frozenset(cs))
    else:
        old_fins_end = old_layers[H_old]  # type: ignore[assignment]
        for idx, (oi, (a, b, h)) in enumerate(layer_nodes[H_new]):
            if a == b and ((2 * h) if growth else -1) in old_fins_end[oi]:
                live_next.add(idx)
                fins_H.append(frozenset({-1}))
            else:
                fins_H.append(frozenset())

    if not live_next:
        return None

    # Backward co-reachability & compact renumbering from layer H_new down to 0
    new_layers: List[object] = [None] * (H_new + 1)
    live_list = sorted(live_next)
    remap_next = {old: idx for idx, old in enumerate(live_list)}
    new_layers[H_new] = [fins_H[i] for i in live_list]

    for c in range(H_new - 1, -1, -1):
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

    return minimize_layered_dag((new_layers, is_odd))


def run_center_ray(L0: int, max_k: int = 8) -> Dict[str, object]:
    print(f"\n=== Open-Left-Boundary (PURE CENTER) Ray Test: L0={L0} on GGGSSSS(GSSS)^k ===", flush=True)
    t0 = time.perf_counter()
    dag: Optional[LayeredDAG] = make_open_center_q_dag(L0)
    sched = "GGGSSSSG" + "SSSG" * max_k
    trace = []
    sc = ""
    for step_i, ch in enumerate(sched, start=1):
        try:
            dag = lift_open_center_dag(dag, ch, max_layer_states=500000)  # type: ignore[arg-type]
        except MemoryError as e:
            print(f"  d={step_i:2d} ({ch}): CAPPED ({e}) ({time.perf_counter()-t0:.2f}s)", flush=True)
            trace.append({"d": step_i, "ch": ch, "status": "CAP", "error": str(e)})
            break
        if dag is None:
            print(f"  !!! d={step_i:2d} ({sc+ch}): PURE CENTER IS EMPTY FOR ALL WIDTHS >= {2*L0+1} !!!", flush=True)
            trace.append({"d": step_i, "ch": ch, "status": "EMPTY"})
            break
        sc += ch
        n_st = dag_total_states(dag)
        H_cur = len(dag[0]) - 1
        n0 = len(dag[0][0])  # type: ignore[arg-type]
        ctrs = sorted({x for f in dag[0][H_cur] for x in f})  # type: ignore[union-attr]
        if ch == "G" or step_i <= 8 or step_i >= 24:
            print(
                f"  d={step_i:2d} ({ch}): H={H_cur:2d} st={n_st:7d} n_layer0={n0:5d} ctrs={ctrs} ({time.perf_counter()-t0:.2f}s)",
                flush=True,
            )
        trace.append({"d": step_i, "ch": ch, "H": H_cur, "states": n_st, "n_layer0": n0, "ctrs": ctrs})
    return {"L0": L0, "trace": trace, "elapsed_s": round(time.perf_counter() - t0, 2)}


def main() -> None:
    res = {}
    for L0 in (12, 16, 20):
        res[str(L0)] = run_center_ray(L0, max_k=7)
        gc.collect()
    ev_dir = Path(__file__).resolve().parent.parent / "evidence"
    (ev_dir / "open_center_ray_test.json").write_text(json.dumps(res, indent=2), encoding="utf-8")
    print("\nSaved evidence/open_center_ray_test.json.", flush=True)


if __name__ == "__main__":
    main()
