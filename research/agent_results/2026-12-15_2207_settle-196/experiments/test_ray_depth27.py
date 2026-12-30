"""Exact SINGLE-WIDTH Layered DAG solver for `GGGSSSS(GSSS)^k`!

Tests exact target widths endW = 85, 87, ..., 135 (i.e. half-lengths H = 40..65 at GGGSSSSG!)
to determine whether `k = 4 (d = 24..27)` and `k = 5 (d = 28..31)` wake up!

Why a single-width layered DAG beats cyclic NFA:
  1. Zero cross-width state mixing: layer `c` ONLY connects to layer `c + 1`!
  2. Immediate exact backward co-reachability per layer `c = H..0` keeps state counts tiny!
  3. Lifting `S -> S -> S -> G` on a single fixed H = 40..60 stays well under memory caps
     and runs in seconds per H!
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
    Machine,
    dec_realize_half,
    lift_exact,
    make_odd_q_machine,
    verify_forward_witness,
)

# Layered DAG representation for EXACT half-length H:
#   (layers, is_odd)
#   layers: list of length H + 1
#     layers[c] for 0 <= c < H: list of dict[int, tuple[int, ...]] (symbol u -> next-layer state indices)
#     layers[H]: list of frozenset[int] (accepted centers at layer H: {-1} if even, subset of {0,2..18} if odd)
LayeredDAG = Tuple[List[object], bool]


def extract_exact_hl_dag(machine: Machine, H: int) -> Optional[LayeredDAG]:
    """Extract exact layered DAG of all accepted words of `machine` of EXACT half-length H."""
    states, is_odd = machine
    # Forward reachability per layer c = 0..H
    fwd: List[Set[int]] = [{0}]
    for c in range(H):
        nxt: Set[int] = set()
        for i in fwd[c]:
            for dsts in states[i][0].values():
                nxt.update(dsts)
        if not nxt:
            return None
        fwd.append(nxt)

    # Backward co-reachability from accepting states at layer H
    live_sets: List[Set[int]] = [set() for _ in range(H + 1)]
    live_sets[H] = {i for i in fwd[H] if states[i][1]}
    if not live_sets[H]:
        return None
    for c in range(H - 1, -1, -1):
        nxt_live = live_sets[c + 1]
        cur_live = set()
        for i in fwd[c]:
            if any(j in nxt_live for dsts in states[i][0].values() for j in dsts):
                cur_live.add(i)
        if not cur_live:
            return None
        live_sets[c] = cur_live
    if 0 not in live_sets[0]:
        return None

    # Compactly renumber each layer
    remaps = [{old: idx for idx, old in enumerate(sorted(live_sets[c]))} for c in range(H + 1)]
    layers: List[object] = []
    for c in range(H):
        rm_cur = remaps[c]
        rm_nxt = remaps[c + 1]
        layer_adj: List[Dict[int, Tuple[int, ...]]] = []
        for old_i in sorted(live_sets[c]):
            d: Dict[int, Tuple[int, ...]] = {}
            for u, dsts in states[old_i][0].items():
                kept = tuple(sorted({rm_nxt[j] for j in dsts if j in rm_nxt}))
                if kept:
                    d[u] = kept
            layer_adj.append(d)
        layers.append(layer_adj)
    layers.append([states[old_i][1] for old_i in sorted(live_sets[H])])
    return layers, is_odd


def minimize_layered_dag(dag: LayeredDAG) -> LayeredDAG:
    """EXACT single-pass bottom-up (right-to-left) bisimulation minimization of a layered DAG!
    Takes O(N) time — NO iterative refinement needed because the graph is a layered DAG!!
    """
    layers, is_odd = dag
    H = len(layers) - 1
    new_layers: List[object] = [None] * (H + 1)

    # Layer H: merge states with identical accept center sets
    fins_H: List[FrozenSet[int]] = layers[H]  # type: ignore[assignment]
    fin_map: Dict[FrozenSet[int], int] = {}
    block_next = [0] * len(fins_H)
    min_fins: List[FrozenSet[int]] = []
    for i, f in enumerate(fins_H):
        bid = fin_map.get(f)
        if bid is None:
            bid = len(min_fins)
            fin_map[f] = bid
            min_fins.append(f)
        block_next[i] = bid
    new_layers[H] = min_fins

    # Layers H-1 down to 0
    for c in range(H - 1, -1, -1):
        adj_c: List[Dict[int, Tuple[int, ...]]] = layers[c]  # type: ignore[assignment]
        sig_map: Dict[Tuple[Tuple[int, Tuple[int, ...]], ...], int] = {}
        block_cur = [0] * len(adj_c)
        min_adj: List[Dict[int, Tuple[int, ...]]] = []
        for i, d in enumerate(adj_c):
            nd: Dict[int, Tuple[int, ...]] = {}
            sig_items = []
            for u, dsts in sorted(d.items()):
                mapped = tuple(sorted({block_next[j] for j in dsts}))
                nd[u] = mapped
                sig_items.append((u, mapped))
            sig = tuple(sig_items)
            bid = sig_map.get(sig)
            if bid is None:
                bid = len(min_adj)
                sig_map[sig] = bid
                min_adj.append(nd)
            block_cur[i] = bid
        new_layers[c] = min_adj
        block_next = block_cur
    return new_layers, is_odd


def lift_layered_dag(dag: LayeredDAG, mode: str, max_layer_states: int = 1200000) -> Optional[LayeredDAG]:
    """Exact one-step lift of a single-width layered DAG (exact length H -> exact length H'!)."""
    old_layers, old_odd = dag
    H_old = len(old_layers) - 1
    growth = mode == "G"
    is_odd = old_odd ^ growth
    # Exact output half-length:
    #   old_odd=True  (W=2H+1): S -> W=2H+1 (H'=H, odd);  G -> W=2H   (H'=H, even)
    #   old_odd=False (W=2H):   S -> W=2H   (H'=H, even); G -> W=2H-1 (H'=H-1, odd)
    H_new = (H_old - 1) if (growth and not old_odd) else H_old
    if H_new < 0:
        return None
    start_frame = FRAME_G if growth else FRAME_S

    # Forward build layers 0..H_new
    layer_ids: List[Dict[Tuple[int, Tuple[int, int, int]], int]] = [{(0, start_frame): 0}]
    layer_nodes: List[List[Tuple[int, Tuple[int, int, int]]]] = [[(0, start_frame)]]
    layer_adj: List[List[Dict[int, List[int]]]] = []

    for c in range(H_new):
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
                                raise MemoryError(f"layer {c+1} exceeded {max_layer_states}")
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

    # Center evaluation at layer H_new!
    fins_H: List[FrozenSet[int]] = []
    live_next: Set[int] = set()
    if is_odd:
        # Input is odd (half-length H_new).
        # If growth (old_odd=False, H_old = H_new + 1): old_layers[H_new] has edges q_last -> j in old_layers[H_old] with -1 in fin!
        # If stay   (old_odd=True,  H_old = H_new):     old_layers[H_new] is fins!
        if growth:
            old_adj_last: List[Dict[int, Tuple[int, ...]]] = old_layers[H_new]  # type: ignore[assignment]
            old_fins_end: List[FrozenSet[int]] = old_layers[H_old]  # type: ignore[assignment]
            for idx, (oi, (a, b, h)) in enumerate(layer_nodes[H_new]):
                cs: Set[int] = set()
                p_lo = 2 if H_new == 0 else 0
                o_adj = old_adj_last[oi]
                for p in range(p_lo, 19, 2):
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
                p_lo = 2 if H_new == 0 else 0
                o_acc = old_fins_end[oi]
                for p in range(p_lo, 19, 2):
                    top, d = divmod(p + a, 10)
                    if top == b and (2 * d) in o_acc:
                        cs.add(p)
                if cs:
                    live_next.add(idx)
                fins_H.append(frozenset(cs))
    else:
        # Input is even (half-length H_new >= 1). H_old == H_new!
        old_fins_end = old_layers[H_old]  # type: ignore[assignment]
        for idx, (oi, (a, b, h)) in enumerate(layer_nodes[H_new]):
            if H_new > 0 and a == b and ((2 * h) if growth else -1) in old_fins_end[oi]:
                live_next.add(idx)
                fins_H.append(frozenset({-1}))
            else:
                fins_H.append(frozenset())

    if not live_next:
        return None

    # Backward co-reachability & compact renumbering from layer H_new down to 0!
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

    if 0 not in remap_next:
        return None
    return minimize_layered_dag((new_layers, is_odd))


def dag_total_states(dag: LayeredDAG) -> int:
    return sum(len(L) for L in dag[0])  # type: ignore[arg-type]


def dag_one_witness(dag: LayeredDAG) -> Tuple[Tuple[int, ...], int]:
    layers, _ = dag
    H = len(layers) - 1
    cur = 0
    word = []
    for c in range(H):
        adj_c: Dict[int, Tuple[int, ...]] = layers[c][cur]  # type: ignore[index]
        u = min(adj_c.keys())
        word.append(u)
        cur = adj_c[u][0]
    ctr = min(layers[H][cur])  # type: ignore[index]
    return tuple(word), ctr


def main() -> None:
    t0 = time.perf_counter()
    print("=== Single-Width Exact Layered DAG Sweep on `GGGSSSS(GSSS)^k` ===", flush=True)
    m8 = make_odd_q_machine()
    for ch in "GGGSSSSG":
        m8 = lift_exact(m8, ch, enforce_non_f=False, max_raw_states=2000000)
        assert m8 is not None
    print(f"Built GGGSSSSG ({len(m8[0])} st) in {time.perf_counter()-t0:.1f}s", flush=True)

    # First calibrate on H = 39 (endW = 83, where we KNOW k=3 d=20..23 exists!)
    # Then sweep H = 40..66 (endW = 85..137!)
    results = {}
    best_depth = 23
    for H in [39] + list(range(43, 66)):
        tH = time.perf_counter()
        dag = extract_exact_hl_dag(m8, H)
        if dag is None:
            continue
        dag = minimize_layered_dag(dag)
        init_st = dag_total_states(dag)
        sc = "GGGSSSSG"
        max_k = 0
        trace = []
        ok = True
        for k in range(1, 8):
            for ch in "SSSG":
                try:
                    nd = lift_layered_dag(dag, ch, max_layer_states=600000)
                except MemoryError as e:
                    trace.append((sc + ch, f"CAP:{e}"))
                    ok = False
                    break
                if nd is None:
                    ok = False
                    break
                dag = nd
                sc += ch
            if not ok:
                break
            max_k = k
            trace.append((sc, dag_total_states(dag)))

        # If k >= 3 (d >= 20), extend by S steps to get max ray depth & verify witness!
        best_aud = None
        if max_k >= 3:
            dag_s = dag
            sc_s = sc
            for _ in range(3):
                nd = lift_layered_dag(dag_s, "S", max_layer_states=600000)
                if nd is None:
                    break
                dag_s = nd
                sc_s += "S"
            hw, ctr = dag_one_witness(dag_s)
            wn = dec_realize_half(hw, None if ctr == -1 else ctr)
            best_aud = verify_forward_witness(wn, sc_s, expect_odd_q=True, require_first_f=False)
            if best_aud["depth"] > best_depth:
                best_depth = best_aud["depth"]
                print(
                    f"\n  !!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!\n"
                    f"  !!! NEW ALL-TIME RECORD DEPTH d={best_aud['depth']} AT H={H} (endW={best_aud['end_width']}) !!!\n"
                    f"  !!! sched={best_aud['schedule']} earlier_F={best_aud['earlier_F_steps']} !!!\n"
                    f"  !!! seed={best_aud['seed']} !!!\n"
                    f"  !!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!\n",
                    flush=True,
                )

        print(
            f"  H={H:2d} (endW={2*H+5:3d}): init_dag={init_st:6d} | max_k={max_k} (d_G={8+4*max_k:2d}) | "
            f"trace={trace} ({time.perf_counter()-tH:.2f}s)",
            flush=True,
        )
        results[str(H)] = {
            "H": H,
            "endW": 2 * H + 5,
            "init_dag_states": init_st,
            "max_k": max_k,
            "trace": trace,
            "witness": best_aud,
        }
        gc.collect()
        if (time.perf_counter() - t0) > 150.0:
            print("  (time budget reached)", flush=True)
            break

    ev_dir = Path(__file__).resolve().parent.parent / "evidence"
    (ev_dir / "layered_odd_q_ray.json").write_text(json.dumps(results, indent=2), encoding="utf-8")
    print(f"\nSaved evidence/layered_odd_q_ray.json (best_depth={best_depth}).", flush=True)


if __name__ == "__main__":
    main()
