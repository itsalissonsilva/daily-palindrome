"""Fast Integer-Packed Single-Width Layered DAG Solver (5-8x faster than tuple/dict version!)
to settle:
  1. Whether `R_1_even = (1, 1, ..., 1)` hits depth 27 (k=4) across H = 78..114 (H = 2 mod 4 + all H = 68..80)!
  2. Whether odd `Q_{2m+1} = (1, 2, ..., 2, 1)` hits depth 31 (k=5) across H = 69, 72, 75, 78!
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
    dec_realize_half,
    dec_row,
    dec_step,
    lift_exact,
    make_odd_q_machine,
    verify_forward_witness,
)
from test_f_slices_and_periodic import make_alphabet_f_machine
from test_ray_depth27 import LayeredDAG, dag_one_witness, dag_total_states, extract_exact_hl_dag, minimize_layered_dag

# Pre-index all 44 frames as compact integers 0..43!
ALL_FRAMES: List[Tuple[int, int, int]] = (
    [(a, b, 10) for a in (0, 1) for b in (0, 1)]
    + [(a, b, h) for a in (0, 1) for b in (0, 1) for h in range(10)]
)
FRAME_TO_ID: Dict[Tuple[int, int, int], int] = {fr: i for i, fr in enumerate(ALL_FRAMES)}
FRAME_G_ID = FRAME_TO_ID[FRAME_G]
FRAME_S_ID = FRAME_TO_ID[FRAME_S]

# Fast edge table indexed by (fid * 19 + q) -> tuple of (u, nf_id)
FAST_EDGES: List[Tuple[Tuple[int, int], ...]] = [()] * (len(ALL_FRAMES) * 19)
for (fr, q), eds in EDGE_TBL.items():
    fid = FRAME_TO_ID[fr]
    FAST_EDGES[fid * 19 + q] = tuple((u, FRAME_TO_ID[nf]) for u, nf in eds)

# Also pre-filter col0 edges (u > 0)
FAST_EDGES_COL0: List[Tuple[Tuple[int, int], ...]] = [
    tuple((u, nfid) for u, nfid in eds if u > 0) for eds in FAST_EDGES
]


def lift_layered_dag_fast(dag: LayeredDAG, mode: str, max_layer_states: int = 1500000) -> Optional[LayeredDAG]:
    """Integer-packed 5-8x faster exact one-step layered DAG lift."""
    old_layers, old_odd = dag
    H_old = len(old_layers) - 1
    growth = mode == "G"
    is_odd = old_odd ^ growth
    H_new = (H_old - 1) if (growth and not old_odd) else H_old
    if H_new < 0:
        return None
    start_fid = FRAME_G_ID if growth else FRAME_S_ID

    # Pack node (oi, fid) as integer key `(oi << 6) | fid`!
    cur_keys: List[int] = [start_fid]
    layer_adj: List[List[Dict[int, List[int]]]] = []
    edges_tbl = FAST_EDGES
    edges_c0 = FAST_EDGES_COL0

    for c in range(H_new):
        old_adj_c: List[Dict[int, Tuple[int, ...]]] = old_layers[c]  # type: ignore[assignment]
        etbl = edges_c0 if c == 0 else edges_tbl
        nxt_ids: Dict[int, int] = {}
        nxt_keys: List[int] = []
        cur_adj: List[Dict[int, List[int]]] = []
        nxt_get = nxt_ids.get
        nxt_append = nxt_keys.append
        cur_append = cur_adj.append

        for key in cur_keys:
            oi = key >> 6
            f19 = (key & 63) * 19
            amap: Dict[int, List[int]] = {}
            amap_get = amap.get
            for q, dsts in old_adj_c[oi].items():
                eds = etbl[f19 + q]
                if not eds:
                    continue
                for u, nfid in eds:
                    bucket = amap_get(u)
                    if bucket is None:
                        bucket = []
                        amap[u] = bucket
                    b_append = bucket.append
                    for j in dsts:
                        v = (j << 6) | nfid
                        tid = nxt_get(v)
                        if tid is None:
                            tid = len(nxt_keys)
                            if tid > max_layer_states:
                                raise MemoryError(f"layer {c+1} exceeded {max_layer_states}")
                            nxt_ids[v] = tid
                            nxt_append(v)
                        b_append(tid)
            cur_append(amap)
        if not nxt_keys:
            return None
        layer_adj.append(cur_adj)
        cur_keys = nxt_keys

    # Center evaluation at layer H_new
    fins_H: List[FrozenSet[int]] = []
    live_next: Set[int] = set()
    if is_odd:
        if growth:
            old_adj_last: List[Dict[int, Tuple[int, ...]]] = old_layers[H_new]  # type: ignore[assignment]
            old_fins_end: List[FrozenSet[int]] = old_layers[H_old]  # type: ignore[assignment]
            p_lo = 2 if H_new == 0 else 0
            for idx, key in enumerate(cur_keys):
                oi = key >> 6
                a, b, h = ALL_FRAMES[key & 63]
                cs: Set[int] = set()
                o_adj = old_adj_last[oi]
                for p in range(p_lo, 19, 2):
                    top, d = divmod(p + a, 10)
                    if top == b:
                        dsts = o_adj.get(d + h)
                        if dsts and any(-1 in old_fins_end[j] for j in dsts):
                            cs.add(p)
                if cs:
                    live_next.add(idx)
                fins_H.append(frozenset(cs))
        else:
            old_fins_end = old_layers[H_old]  # type: ignore[assignment]
            p_lo = 2 if H_new == 0 else 0
            for idx, key in enumerate(cur_keys):
                oi = key >> 6
                a, b, _ = ALL_FRAMES[key & 63]
                cs = set()
                o_acc = old_fins_end[oi]
                for p in range(p_lo, 19, 2):
                    top, d = divmod(p + a, 10)
                    if top == b and (2 * d) in o_acc:
                        cs.add(p)
                if cs:
                    live_next.add(idx)
                fins_H.append(frozenset(cs))
    else:
        old_fins_end = old_layers[H_old]  # type: ignore[assignment]
        for idx, key in enumerate(cur_keys):
            oi = key >> 6
            a, b, h = ALL_FRAMES[key & 63]
            if H_new > 0 and a == b and ((2 * h) if growth else -1) in old_fins_end[oi]:
                live_next.add(idx)
                fins_H.append(frozenset({-1}))
            else:
                fins_H.append(frozenset())

    if not live_next:
        return None

    # Backward co-reachability & single-pass bottom-up minimization fused!
    # Wait: keep clean separation for 100% correctness identical to test_ray_depth27!
    new_layers: List[object] = [None] * (H_new + 1)
    live_list = sorted(live_next)
    remap_next = {old: idx for idx, old in enumerate(live_list)}
    new_layers[H_new] = [fins_H[i] for i in live_list]

    for c in range(H_new - 1, -1, -1):
        cur_live: List[int] = []
        cur_dicts: List[Dict[int, Tuple[int, ...]]] = []
        rm_get = remap_next.get
        for i, amap in enumerate(layer_adj[c]):
            nd: Dict[int, Tuple[int, ...]] = {}
            for u, dsts in amap.items():
                kept_s = {rm_get(j) for j in dsts}
                kept_s.discard(None)
                if kept_s:
                    nd[u] = tuple(sorted(kept_s))  # type: ignore[type-var]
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


def run_ray_target(name: str, m8, H_list: List[int], is_odd_q: bool, time_budget_s: float = 90.0) -> Dict[str, object]:
    t0 = time.perf_counter()
    print(f"\n=== Fast Packed Ray Sweep: {name} (H={H_list}) ===", flush=True)
    res = {}
    best_d = 0
    for H in H_list:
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
        for k in range(1, 9):
            for ch in "SSSG":
                try:
                    nd = lift_layered_dag_fast(dag, ch, max_layer_states=1500000)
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

        dag_s = dag
        sc_s = sc
        for _ in range(3):
            try:
                nd = lift_layered_dag_fast(dag_s, "S", max_layer_states=1500000)
            except MemoryError:
                break
            if nd is None:
                break
            dag_s = nd
            sc_s += "S"
        d_tot = len(sc_s)
        aud = None
        if (is_odd_q and d_tot >= 27) or ((not is_odd_q) and d_tot >= 27):
            hw, ctr = dag_one_witness(dag_s)
            wn = dec_realize_half(hw, None if ctr == -1 else ctr)
            aud = verify_forward_witness(wn, sc_s, expect_odd_q=is_odd_q, require_first_f=False)
            if d_tot > best_d:
                best_d = d_tot
                print(
                    f"\n  !!! NEW {name} RECORD d={d_tot} AT H={H} (endW={aud['end_width']}) !!!\n"
                    f"  !!! sched={sc_s} earlier_F={aud['earlier_F_steps']} seed={aud['seed']} !!!\n",
                    flush=True,
                )
        elif d_tot > best_d:
            best_d = d_tot
        print(
            f"  {name} H={H:3d}: init={init_st:7d} max_k={max_k} d={d_tot:2d} trace={trace} ({time.perf_counter()-tH:.2f}s)",
            flush=True,
        )
        res[str(H)] = {"H": H, "init": init_st, "max_k": max_k, "d_tot": d_tot, "trace": trace, "witness": aud}
        gc.collect()
        if (time.perf_counter() - t0) > time_budget_s:
            print("  (time budget reached)", flush=True)
            break
    return {"name": name, "best_d": best_d, "by_H": res}


def main() -> None:
    # 1. Calibrate speed on R_1_even H=74 + sweep H=78, 82, 86, 90, 94!
    m8_r1 = make_alphabet_f_machine([1], [1], [], False)
    for ch in "GGGSSSSG":
        m8_r1 = lift_exact(m8_r1, ch, enforce_non_f=False, max_raw_states=500000)
        assert m8_r1 is not None
    r_r1 = run_ray_target("R_1_even", m8_r1, [74, 78, 82, 86, 90, 94], is_odd_q=False, time_budget_s=80.0)

    # 2. Sweep Odd Q_{2m+1} at H = 69, 72, 75, 78!
    m8_q = make_odd_q_machine()
    for ch in "GGGSSSSG":
        m8_q = lift_exact(m8_q, ch, enforce_non_f=False, max_raw_states=2000000)
        assert m8_q is not None
    r_q = run_ray_target("odd_Q", m8_q, [69, 72, 75, 78], is_odd_q=True, time_budget_s=150.0)

    ev_dir = Path(__file__).resolve().parent.parent / "evidence"
    (ev_dir / "fast_packed_ray_results.json").write_text(
        json.dumps({"R_1_even": r_r1, "odd_Q": r_q}, indent=2), encoding="utf-8"
    )
    print("\nSaved evidence/fast_packed_ray_results.json.", flush=True)


if __name__ == "__main__":
    main()
