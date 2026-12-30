"""1. Check ALL surviving schedules through depth 8 on ALL of F (F_even and F_odd)
   WITH `First` (`enforce_non_f = True`, NO earlier visit to F!) enforced via exact
   layered DAGs! Does enforcing `First` eliminate ANY additional schedule on all of F?
2. Attack the SOLE remaining open node `GSSSGSGSGSS` of `Q^(3)_even` and `Q^(3)_odd`
   (`Q^(3)_W = (3, 6, ..., 6, 3)`) via exact prefix-kill / bounded layered DAG!
"""

from __future__ import annotations

import json
from pathlib import Path
import time
from typing import Dict, FrozenSet, List, Optional, Set, Tuple

from odd_q_explorer import (
    EDGE_TBL,
    FRAME_G,
    FRAME_S,
    dec_realize_half,
    extract_outer_prefixes,
    lift_exact,
    min_accepted_half_len,
    relaxed_outer_parents,
    shortest_witness,
    try_prefix_obstruction,
    verify_forward_witness,
)
from analyze_ggsg_and_solitons import make_all_f_machine
from settle_gggssssgs import make_const_q_machine
from test_ray_depth27 import (
    LayeredDAG,
    dag_one_witness,
    dag_total_states,
    extract_exact_hl_dag,
    lift_layered_dag,
    minimize_layered_dag,
)


def lift_layered_dag_first_f(dag: LayeredDAG, mode: str, max_layer_states: int = 120000) -> Optional[LayeredDAG]:
    """Exact one-step layered-DAG lift ENFORCING non-F (at least one pair/center >= 10)!"""
    old_layers, old_odd = dag
    H_old = len(old_layers) - 1
    growth = mode == "G"
    is_odd = old_odd ^ growth
    H_new = (H_old - 1) if (growth and not old_odd) else H_old
    if H_new < 0:
        return None
    start_frame = FRAME_G if growth else FRAME_S

    # State tuple: (oi, frame, seen_ge10)
    layer_ids: List[Dict[Tuple[int, Tuple[int, int, int], int], int]] = [{(0, start_frame, 0): 0}]
    layer_nodes: List[List[Tuple[int, Tuple[int, int, int], int]]] = [[(0, start_frame, 0)]]
    layer_adj: List[List[Dict[int, List[int]]]] = []

    for c in range(H_new):
        old_adj_c: List[Dict[int, Tuple[int, ...]]] = old_layers[c]  # type: ignore[assignment]
        nxt_ids: Dict[Tuple[int, Tuple[int, int, int], int], int] = {}
        nxt_nodes: List[Tuple[int, Tuple[int, int, int], int]] = []
        cur_adj: List[Dict[int, List[int]]] = []
        is_col0 = c == 0
        for oi, frame, seen in layer_nodes[c]:
            amap: Dict[int, List[int]] = {}
            for q, dsts in old_adj_c[oi].items():
                eds = EDGE_TBL.get((frame, q))
                if not eds:
                    continue
                for u, nf in eds:
                    if is_col0 and u == 0:
                        continue
                    ns = 1 if (seen or u >= 10) else 0
                    bucket = amap.get(u)
                    for j in dsts:
                        v = (j, nf, ns)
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

    fins_H: List[FrozenSet[int]] = []
    live_next: Set[int] = set()
    if is_odd:
        if growth:
            old_adj_last: List[Dict[int, Tuple[int, ...]]] = old_layers[H_new]  # type: ignore[assignment]
            old_fins_end: List[FrozenSet[int]] = old_layers[H_old]  # type: ignore[assignment]
            for idx, (oi, (a, b, h), seen) in enumerate(layer_nodes[H_new]):
                cs: Set[int] = set()
                p_lo = 2 if H_new == 0 else 0
                o_adj = old_adj_last[oi]
                for p in range(p_lo, 19, 2):
                    if not seen and p < 10:
                        continue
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
            for idx, (oi, (a, b, _), seen) in enumerate(layer_nodes[H_new]):
                cs = set()
                p_lo = 2 if H_new == 0 else 0
                o_acc = old_fins_end[oi]
                for p in range(p_lo, 19, 2):
                    if not seen and p < 10:
                        continue
                    top, d = divmod(p + a, 10)
                    if top == b and (2 * d) in o_acc:
                        cs.add(p)
                if cs:
                    live_next.add(idx)
                fins_H.append(frozenset(cs))
    else:
        old_fins_end = old_layers[H_old]  # type: ignore[assignment]
        for idx, (oi, (a, b, h), seen) in enumerate(layer_nodes[H_new]):
            if H_new > 0 and seen and a == b and ((2 * h) if growth else -1) in old_fins_end[oi]:
                live_next.add(idx)
                fins_H.append(frozenset({-1}))
            else:
                fins_H.append(frozenset())

    if not live_next:
        return None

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


def scan_first_f_d5_to_d8() -> Dict[str, object]:
    print("=== 1. FIRST-F Enforced Schedule Scan on ALL of F (Depths 5..8) ===", flush=True)
    t0 = time.perf_counter()
    f2 = {(p0, p1) for p0 in range(1, 10) for p1 in range(10)}
    surv_by_d: Dict[int, List[str]] = {}
    cur_f = {"": f2}
    for d in range(1, 9):
        nxt = {}
        for sc, ws in cur_f.items():
            for ch in ("G", "S"):
                nsc = sc + ch
                if nsc == "GGSG":
                    continue
                nws = {p for w in ws for p in relaxed_outer_parents(w, ch)}
                if nws:
                    nxt[nsc] = nws
        cur_f = nxt
        if d >= 5:
            surv_by_d[d] = sorted(cur_f.keys())

    out: Dict[str, object] = {}
    for target_d in (5, 6, 7, 8):
        cands = surv_by_d[target_d]
        suspects = {}
        for is_odd in (False, True):
            tag = "F_odd" if is_odd else "F_even"
            root_m = make_all_f_machine(is_odd)
            unproven = set(cands)
            for H in range(2, 10):
                if not unproven:
                    break
                dag0 = minimize_layered_dag(extract_exact_hl_dag(root_m, H))  # type: ignore[arg-type]
                allowed: Set[str] = {""}
                for sc in unproven:
                    for i in range(1, len(sc) + 1):
                        allowed.add(sc[:i])

                def dfs(sc: str, dag: LayeredDAG) -> None:
                    if len(sc) == target_d:
                        unproven.discard(sc)
                        return
                    for ch in ("G", "S"):
                        nsc = sc + ch
                        if nsc not in allowed:
                            continue
                        try:
                            nd = lift_layered_dag_first_f(dag, ch, max_layer_states=80000)
                        except MemoryError:
                            continue
                        if nd is not None:
                            dfs(nsc, nd)

                dfs("", dag0)
            suspects[tag] = sorted(unproven)
            print(
                f"  First-F Depth {target_d} {tag:6s}: proved LIVE at H<=9: {len(cands)-len(unproven):2d}/{len(cands):2d}, "
                f"SUSPECTS={suspects[tag]}",
                flush=True,
            )
        out[f"d{target_d}"] = suspects
    out["elapsed_s"] = round(time.perf_counter() - t0, 2)
    return out


def attack_q3_sole_leaf() -> Dict[str, object]:
    """Check the SOLE remaining open node `GSSSGSGSGSS` of Q^(3)_even and Q^(3)_odd!"""
    print("\n=== 2. Attacking SOLE Open Leaf `GSSSGSGSGSS` of Q^(3)_even and Q^(3)_odd ===", flush=True)
    out = {}
    for is_odd in (False, True):
        tag = f"Q3_{'odd' if is_odd else 'even'}"
        t0 = time.perf_counter()
        m = make_const_q_machine(3, is_odd)
        for ch in "GSSSGSGSGSS":
            m = lift_exact(m, ch, enforce_non_f=False, max_raw_states=1500000)
            assert m is not None
        hl = min_accepted_half_len(m)
        print(f"  {tag} `GSSSGSGSGSS`: states={len(m[0])}, min_hl={hl}", flush=True)
        # Try stronger prefix kill up to L=10, r=8!
        pk = try_prefix_obstruction(m, max_L=10, max_steps=8, word_cap=30000)
        if pk is not None and pk["all_widths_covered"]:
            b = 11 + int(pk["steps"]) - 1
            print(f"  !!! [CLOSED ALL WIDTHS] {tag} `GSSSGSGSGSS` killed at L={pk['L']}, r={pk['steps']} => ALL Q^(3) depth <= {b} !!!", flush=True)
            out[tag] = {"closed": True, "bound": b, "cert": pk}
        else:
            # Check outer prefix counts L=1..10 and children G, S!
            pcounts = {}
            for L in range(1, min(hl, 10) + 1):
                ws = extract_outer_prefixes(m, L, cap=20000)
                if ws is None:
                    break
                pcounts[L] = len(ws)
            print(f"  {tag} NOT union-killed (L<=10,r<=8); pcounts={pcounts}", flush=True)
            # Check children G and S at L=8!
            ws8 = extract_outer_prefixes(m, min(hl, 8), cap=20000)
            g_cnt = len({p for w in ws8 for p in relaxed_outer_parents(w, "G")}) if ws8 else -1
            s_cnt = len({p for w in ws8 for p in relaxed_outer_parents(w, "S")}) if ws8 else -1
            print(f"  {tag} at L={min(hl,8)}: G->{g_cnt}, S->{s_cnt}", flush=True)
            out[tag] = {"closed": False, "min_hl": hl, "pcounts": pcounts, "g_cnt": g_cnt, "s_cnt": s_cnt}
    return out


def main() -> None:
    r1 = scan_first_f_d5_to_d8()
    r2 = attack_q3_sole_leaf()
    ev_dir = Path(__file__).resolve().parent.parent / "evidence"
    (ev_dir / "first_f_d5_d8_and_q3.json").write_text(
        json.dumps({"first_f_d5_d8": r1, "q3_leaf": r2}, indent=2), encoding="utf-8"
    )
    print("\nSaved evidence/first_f_d5_d8_and_q3.json.", flush=True)


if __name__ == "__main__":
    main()
